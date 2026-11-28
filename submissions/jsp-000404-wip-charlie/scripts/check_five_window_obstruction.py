"""Independent exact checks; no solver, generator, or research-module imports.

The all-retiming conclusion concerns the reconstructed cyclic incident orders,
integer times and period nine. Euclidean realizability is not claimed.
"""
import json
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EVIDENCE = ROOT / 'verification/five-window-obstruction-20261128'


def check(w, require_large=True):
    n, q = w['size'], w['doubled_period']
    pairs = list(combinations(range(n), 2))
    values = w['times']
    assert len(values) == len(pairs) and all(type(t) is int and 0 <= t < q for t in values)
    times = dict(zip(pairs, values))
    for i, j, k in combinations(range(n), 3):
        a, b, c = times[i, j], times[i, k], times[j, k]
        assert min(a, c) <= b <= max(a, c)
        assert abs(a-c) >= 2 and abs(a-b) <= q-2 and abs(b-c) <= q-2
    order = list(range(n))
    orders, events = [], []
    signs = [[0]*q for _ in range(n)]
    for phase in range(q):
        orders.append(order[:])
        pending = {p for p in pairs if times[p] == phase}
        while pending:
            available = [p for p in sorted(pending) if order.index(p[0])+1 == order.index(p[1])]
            assert available
            a, b = available[0]
            at = order.index(a)
            order[at:at+2] = [b, a]
            for v, sign in ((a, 1), (b, -1)):
                assert signs[v][phase] in (0, sign)
                signs[v][phase] = sign
            events.append((a, b))
            pending.remove((a, b))
    assert order == list(reversed(range(n))) and len(events) == len(pairs)
    for row in signs:
        for t in range(q):
            following = row[(t+1) % q] * (-1 if t == q-1 else 1)
            assert not row[t] or not following or row[t] == following
    heights = []
    for start in range(q):
        end = start+5
        target = orders[end % q][::(-1 if end >= q else 1)]
        ranks = {v: i for i, v in enumerate(target)}
        lengths = []
        for i, v in enumerate(orders[start]):
            lengths.append(1+max((lengths[j] for j in range(i)
                                 if ranks[orders[start][j]] > ranks[v]), default=0))
        heights.append(max(lengths))
    assert heights == w['window_sizes']
    if require_large:
        assert min(heights) >= 6
    return pairs, events, heights


def all_retimings(w, pairs, events):
    n, q, m = w['size'], w['doubled_period'], len(pairs)
    index = {p: i for i, p in enumerate(pairs)}
    arcs = []
    for v in range(n):
        incident = [index[p] for p in events if v in p]
        for j, a in enumerate(incident):
            b = incident[(j+1) % len(incident)]
            seam = j == len(incident)-1
            same = (pairs[a][0] == v) == (pairs[b][0] == v)
            cost = q*int(seam)-2*int(same if seam else not same)
            assert w['times'][a]-w['times'][b] <= cost
            arcs.append((a, b, cost))
    # An arc u->v of cost c means H(u)-H(v)<=c. Every path
    # therefore supplies a valid inequality, independently of optimality.
    distance = [[None]*m for _ in range(m)]
    for i in range(m):
        distance[i][i] = 0
    for a, b, c in arcs:
        old = distance[a][b]
        distance[a][b] = c if old is None else min(old, c)
    for k in range(m):
        for i in range(m):
            if distance[i][k] is None:
                continue
            for j in range(m):
                if distance[k][j] is None:
                    continue
                via = distance[i][k]+distance[k][j]
                if distance[i][j] is None or via < distance[i][j]:
                    distance[i][j] = via
    assert all(distance[i][i] == 0 for i in range(m))
    assert all(distance[i][0] is not None and distance[0][i] is not None for i in range(m))
    lower = [-distance[0][i] for i in range(m)]
    upper = [distance[i][0] for i in range(m)]
    reference = json.loads((EVIDENCE/'retiming-bounds.json').read_text())
    assert reference['root'] == 0 and reference['lower'] == lower and reference['upper'] == upper
    for start, vertices in enumerate(reference['cliques']):
        assert len(vertices) == len(set(vertices)) == 6
        for pair in combinations(sorted(vertices), 2):
            a = index[pair]
            assert lower[a] <= upper[a]
            assert all((t-start) % q < 5 for t in range(lower[a], upper[a]+1))
    return {'arcs': len(arcs), 'all_integer_retimings_excluded': True,
            'universal_six_cliques': reference['cliques']}


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled; do not use python -O')
    w = json.loads((EVIDENCE/'witness.json').read_text())
    pairs, events, heights = check(w)
    report = {'status': 'PASS', 'size': w['size'], 'period': w['doubled_period'],
              'window_sizes': heights, **all_retimings(w, pairs, events)}
    larger = json.loads((EVIDENCE/'nineteen-wire.json').read_text())
    check(larger)
    report['nineteen_wire_window_sizes'] = larger['window_sizes']
    collapse = json.loads((EVIDENCE/'collapse-check.json').read_text())
    successes = {}
    for entry, clock in zip(collapse, (w, larger), strict=True):
        n, q = clock['size'], clock['doubled_period']
        times = dict(zip(combinations(range(n), 2), clock['times']))
        successes[entry['source']] = []
        for phase in entry['phases']:
            colours, cut = phase['colouring'], phase['phase']
            if colours is None:
                continue  # Negative colouring search results are not certified here.
            assert len(colours) == n and set(colours) <= {0, 1}
            order = sorted(range(n), key=lambda v: sum(
                (u < v) == ((times[min(u, v), max(u, v)]-cut)//q % 2 == 0)
                for u in range(n) if u != v))
            contracted = {p: max(0, (t-cut) % q-2) for p, t in times.items()}
            for i, j, k in combinations(order, 3):
                if colours[i] != colours[j] or colours[j] != colours[k]:
                    continue
                a, b, c = [contracted[tuple(sorted(p))]
                           for p in ((i, j), (i, k), (j, k))]
                assert min(a, c) <= b <= max(a, c)
                assert abs(a-c) >= 2 and abs(a-b) <= q-4 and abs(b-c) <= q-4
            successes[entry['source']].append(cut)
    report['verified_successful_collapse_phases'] = successes
    minimum = json.loads((EVIDENCE/'minimum-phase.json').read_text())
    minimum_pairs, _, _ = check(minimum, require_large=False)
    minimum_times = dict(zip(minimum_pairs, minimum['times']))
    assert minimum['doubled_period'] == 9 and minimum['bad_cut'] == 1
    event_counts = [minimum['times'].count(t) for t in range(9)]
    active_counts = [len({v for p, t in minimum_times.items() if t == phase for v in p})
                     for phase in range(9)]
    assert event_counts[2] == 1 and active_counts[2] == 2
    assert all(event_counts[t] > 1 and active_counts[t] > 2 for t in range(9) if t != 2)
    core = minimum['core']
    assert len(core) == len(set(core)) == 5
    quotient = lambda t: 0 if t == 0 else max(1, t-2)
    for i, j, k in combinations(sorted(core), 3):
        assert abs(quotient(minimum_times[i, j])-quotient(minimum_times[j, k])) < 2
    report['unique_minimum_phase_has_bad_K5'] = {
        'middle_phase': 2, 'event_counts': event_counts, 'active_counts': active_counts}
    # This checker does not certify nonextendibility; that is a separate DP check.
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()

"""Exact finite rejection of proper final odd cores for one canonical clock.

Standard library only. This is outside the Lean proof chain. A weaker MIS
encoding is checked too, to delimit precisely what the obstruction excludes.
"""
import json
from itertools import combinations
from pathlib import Path
from check_half_grid_independent_encoding import check_example


def main():
    if not __debug__:
        raise RuntimeError('Assertions must remain enabled')
    root = Path('verification/canonical-proper-core-obstruction-20261128')
    data = json.loads((root / 'witness.json').read_text())
    n, q = data['size'], data['doubled_period']
    assert (n, q) == (11, 9)
    pairs = list(combinations(range(n), 2))
    index = {p: i for i, p in enumerate(pairs)}
    values = data['initial_times']
    assert len(values) == len(pairs) and all(type(t) is int and 0 <= t < q for t in values)
    times = dict(zip(pairs, values))
    for i, j, k in combinations(range(n), 3):
        a, b, c = times[i, j], times[i, k], times[j, k]
        assert min(a, c) <= b <= max(a, c)
        assert abs(a-c) >= 2 and abs(a-b) <= q-2 and abs(b-c) <= q-2
    current, rank, previous = list(range(n)), {}, -1
    for k, (t, a, b) in enumerate(data['events']):
        assert a < b and (a, b) not in rank and previous <= t == times[a, b]
        previous = t
        left, right = current.index(a), current.index(b)
        assert abs(left-right) == 1
        current[left], current[right] = current[right], current[left]
        rank[a, b] = k
    assert set(rank) == set(pairs) and current == list(reversed(range(n)))
    arcs = []
    for wire in range(n):
        incident = sorted((p for p in pairs if wire in p), key=rank.__getitem__)
        for k, first in enumerate(incident):
            last = incident[(k+1) % len(incident)]
            wrap = int(k == len(incident)-1)
            same = (first[0] == wire) == (last[0] == wire)
            arcs.append((index[first], index[last], q*wrap-2*int(same if wrap else not same)))
    assert all(values[a] <= values[b]+c for a, b, c in arcs)
    # Every relaxation preserves being an upper bound for every feasible H <= 0.
    # The final feasible fixed point is therefore the greatest such H.
    potential = [0]*len(pairs)
    for _ in range(len(pairs)):
        changed = False
        for a, b, c in arcs:
            if potential[a] > potential[b]+c:
                potential[a] = potential[b]+c
                changed = True
        if not changed:
            break
    else:
        raise AssertionError('Relaxation did not stabilize')
    assert potential == data['canonical_times']
    assert all(potential[a] <= potential[b]+c for a, b, c in arcs)
    positive, negative = [0]*n, [0]*n
    for (a, b), t in zip(pairs, potential):
        plus, minus = (a, b) if t % 2 == 0 else (b, a)
        positive[plus] |= 1 << (t % q)
        negative[minus] |= 1 << (t % q)
    rows = list(zip(positive, negative))
    assert [list(r) for r in rows] == data['rows']
    assert all(not p & nn for p, nn in rows)
    candidates = proper = incompatible = 0
    for length in range(5, q+1, 2):
        for core in combinations(range(q), length):
            if not all((core[(i+1) % length]-a) % q % 2 for i, a in enumerate(core)):
                continue
            candidates += 1
            edges = list(zip(core, core[1:]+core[:1]))
            if any(mask >> a & 1 and mask >> b & 1
                   for p, nn in rows for mask in (p, nn) for a, b in edges):
                continue
            proper += 1
            mask = sum(1 << a for a in core)
            codes = []
            for code in range(1 << q):
                if code & ~mask:
                    continue
                if any(code >> a & 1 and code >> b & 1 for a, b in edges):
                    continue
                if not all(code >> a & 1 or code >> core[(i-1) % length] & 1
                           or code >> core[(i+1) % length] & 1 for i, a in enumerate(core)):
                    continue
                codes.append(code)
            for flip in (False, True):
                oriented = [(nn, p) if flip else (p, nn) for p, nn in rows]
                assert any(not any(code & p == p & mask and not code & nn for code in codes)
                           for p, nn in oriented), 'A proper core encoding exists'
                incompatible += 1
    assert data['encoding']['times'] == potential
    check_example(data['encoding'])
    report = dict(scope='Exact finite checker, not Lean or the original geometric theorem',
                  events=len(pairs), triangles=165, arcs=len(arcs), candidate_cores=candidates,
                  proper_cores=proper, incompatible_proper_core_polarities=incompatible,
                  weaker_encoding=True)
    (root / 'exact-check.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()

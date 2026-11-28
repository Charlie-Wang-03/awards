"""Exact polynomial one-wire extension DP and independent regression checks.

Only standard-library integer/set operations are used. The DP theorem is
proved in SINGLE_WIRE_INSERTION_RESEARCH.md; it is not a Lean theorem yet.
"""
import hashlib
import json
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def triangle(a, b, c, q):
    return (min(a, c) <= b <= max(a, c) and abs(a-c) >= 2 and
            abs(a-b) <= q-2 and abs(b-c) <= q-2)


def valid_clock(n, q, times):
    return (all(0 <= t < q for t in times.values()) and
            all(triangle(times[i, j], times[i, k], times[j, k], q)
                for i, j, k in combinations(range(n), 3)))


def extended_clock(n, q, times, position, new_times):
    order = list(range(n))
    order.insert(position, n)
    values = {}
    for i, j in combinations(range(n+1), 2):
        u, v = order[i], order[j]
        values[i, j] = new_times[v if u == n else u] if n in (u, v) else times[u, v]
    assert valid_clock(n+1, q, values)
    return values


class InsertionDP:
    def __init__(self, n, q, times):
        assert q >= 3 and valid_clock(n, q, times)
        self.n, self.q, self.times = n, q, times
        order = list(range(n))
        self.orders = [tuple(order)]
        self.events = []
        signs = [[0]*q for _ in range(n)]
        for phase in range(q):
            pending = {p for p, t in times.items() if t == phase}
            while pending:
                ready = next((p for p in sorted(pending)
                              if abs(order.index(p[0])-order.index(p[1])) == 1), None)
                assert ready is not None
                i, j = ready
                assert order.index(i)+1 == order.index(j)
                r = order.index(i)
                order[r], order[r+1] = order[r+1], order[r]
                for v, sign in ((i, 1), (j, -1)):
                    assert signs[v][phase] in (0, sign)
                    signs[v][phase] = sign
                self.events.append((phase, i, j))
                pending.remove(ready)
            self.orders.append(tuple(order))
        assert order == list(reversed(range(n)))
        for v in range(n):
            for phase in range(q):
                following = signs[v][(phase+1) % q] * (-1 if phase+1 == q else 1)
                assert not signs[v][phase] or not following or signs[v][phase] == following

        self.prefixes = []
        for order in self.orders:
            prefix, masks = 0, [0]
            for v in order:
                prefix |= 1 << v
                masks.append(prefix)
            self.prefixes.append(masks)

        eligible = {}
        for phase in range(q):
            for movement in (-1, 1):
                mask = 0
                for v in range(n):
                    allowed = True
                    for delta in (-1, 0, 1):
                        lift = phase+delta
                        sign = signs[v][lift % q] * (-1 if lift < 0 or lift >= q else 1)
                        if sign and sign != -movement:
                            allowed = False
                    if allowed:
                        mask |= 1 << v
                eligible[phase, movement] = mask

        self.transitions = []
        for phase in range(q):
            by_slot = [[] for _ in range(n+1)]
            for r, x in enumerate(self.prefixes[phase]):
                for s, y in enumerate(self.prefixes[phase+1]):
                    if x == y:
                        movement = 0
                    elif x & y == x:
                        movement = 1
                    elif x & y == y:
                        movement = -1
                    else:
                        continue
                    crossed = x ^ y
                    if movement and crossed & ~eligible[phase, movement]:
                        continue
                    by_slot[r].append((s, movement, crossed))
            self.transitions.append(by_slot)

    def solve(self, position, forced_vertices=(), allowed_phases=(), enumerate_limit=10):
        n, q = self.n, self.q
        left = (1 << position)-1
        right = ((1 << n)-1) ^ left
        forced = sum(1 << v for v in forced_vertices)
        allowed_phases = set(allowed_phases)
        start = (position, 0, 0)
        counts = {start: 1}
        parents = []
        layer_sizes = [1]
        for phase in range(q):
            following, links = {}, {}
            for state, count in counts.items():
                r, previous, first = state
                for s, movement, crossed in self.transitions[phase][r]:
                    if previous and movement and previous != movement:
                        continue
                    permitted = right if movement == 1 else left
                    if movement and crossed & ~permitted:
                        continue
                    if phase not in allowed_phases and crossed & forced:
                        continue
                    key = (s, movement, movement if phase == 0 else first)
                    following[key] = following.get(key, 0)+count
                    links.setdefault(key, []).append((state, crossed))
            counts = following
            parents.append(links)
            layer_sizes.append(len(counts))
        endpoints = [state for state in counts if state[0] == n-position and
                     not (state[1] and state[2] and state[1] == state[2])]
        total = sum(counts[state] for state in endpoints)
        examples = []

        def recover(t, state, new_times):
            if len(examples) >= enumerate_limit:
                return
            if t == 0:
                assert all(x is not None for x in new_times)
                extended_clock(n, q, self.times, position, new_times)
                examples.append(new_times)
                return
            for previous, crossed in parents[t-1][state]:
                updated = list(new_times)
                for v in range(n):
                    if crossed >> v & 1:
                        assert updated[v] is None
                        updated[v] = t-1
                recover(t-1, previous, updated)

        for state in endpoints:
            recover(q, state, [None]*n)
        assert len({tuple(x) for x in examples}) == len(examples)
        return dict(position=position, count=total, examples=examples, layer_sizes=layer_sizes)


def brute_small():
    n, q = 3, 5
    pairs = list(combinations(range(n), 2))
    clocks = branches = 0
    for values in product(range(q), repeat=len(pairs)):
        times = dict(zip(pairs, values))
        if not valid_clock(n, q, times):
            continue
        dp = InsertionDP(n, q, times)
        clocks += 1
        for position in range(n+1):
            old_order = list(range(n))
            old_order.insert(position, n)
            count = 0
            for new_times in product(range(q), repeat=n):
                augmented = {}
                for i, j in combinations(range(n+1), 2):
                    u, v = old_order[i], old_order[j]
                    augmented[i, j] = (new_times[v if u == n else u]
                                      if n in (u, v) else times[u, v])
                count += valid_clock(n+1, q, augmented)
            assert dp.solve(position, enumerate_limit=0)['count'] == count
            branches += 1
    return dict(old_clocks=clocks, initial_slot_cases=branches,
                new_vectors_per_case=q**n, status='PASS')


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled; do not use python -O')
    source_path = ROOT / 'verification/critical-clock-core-20261105/witnesses.json'
    source = json.loads(source_path.read_text(encoding='utf-8'))['witnesses'][1]
    n, q = source['size'], source['doubled_period']
    times = dict(zip(combinations(range(n), 2), source['times']))
    dp = InsertionDP(n, q, times)
    unrestricted = [dp.solve(position) for position in range(n+1)]
    assert sum(item['count'] for item in unrestricted) == 3
    assert [i for i, item in enumerate(unrestricted) if item['count']] == [1]
    cliques = [s for s in combinations(range(n), 5)
               if all(1 <= times[p] < 6 for p in combinations(s, 2))]
    assert len(cliques) == 9
    forced = []
    for clique in cliques:
        for position in range(n+1):
            result = dp.solve(position, clique, range(1, 6), enumerate_limit=0)
            assert result['count'] == 0
            forced.append(dict(clique=clique, position=position,
                               reachable_layer_sizes=result['layer_sizes'], count=0))
    regression = brute_small()
    larger_path = ROOT / 'verification/five-window-obstruction-20261128/nineteen-wire.json'
    larger = json.loads(larger_path.read_text(encoding='utf-8'))
    larger_n, larger_q = larger['size'], larger['doubled_period']
    larger_times = dict(zip(combinations(range(larger_n), 2), larger['times']))
    larger_dp = InsertionDP(larger_n, larger_q, larger_times)
    counts = [larger_dp.solve(slot, enumerate_limit=0)['count']
              for slot in range(larger_n+1)]
    assert counts == larger['extension_counts'] == [0]*20
    evidence = dict(status='PASS', source=str(source_path.relative_to(ROOT)),
                    source_sha256=hashlib.sha256(source_path.read_bytes()).hexdigest(),
                    size=n, doubled_period=q, unrestricted=unrestricted,
                    forced_old_five_clique_tests=forced, brute_force_regression=regression,
                    nineteen_wire_nonextendibility=counts,
                    scope='one added wire with all old pair times fixed; not an all-q theorem')
    output = ROOT / 'verification/single-wire-extension-20261110/exact-check.json'
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(evidence, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(dict(status='PASS', types=3, forced_tests=len(forced),
                         brute_force_regression=regression,
                         examples=unrestricted[1]['examples'])))


if __name__ == '__main__':
    main()

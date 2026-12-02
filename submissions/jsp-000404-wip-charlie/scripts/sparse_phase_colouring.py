"""Exact sparse-phase colouring witnesses; universal existence is unproved.

Given a normalized odd-period coherent clock, search an odd-gap five-coordinate
core whose crossing graph admits five colours. Adjacent complementary pairs
then give binary coordinates. Every returned combined code is checked directly.
The bounded backtracking search is not a Lean proof and a node limit is UNKNOWN.
"""
import argparse
import json
from itertools import combinations
from pathlib import Path


def five_colouring(adj, limit=100000, initial_clique=()):
    """DSATUR, with sound colour-name symmetry breaking."""
    n = len(adj)
    colours = [-1] * n
    nodes = 0
    assert all(v in adj[u] for u, v in combinations(initial_clique, 2))
    if len(initial_clique) > 5:
        return None, 0, 'unsat'
    for c, v in enumerate(initial_clique):
        colours[v] = c

    def visit(remaining, used):
        nonlocal nodes
        nodes += 1
        if nodes > limit:
            raise TimeoutError('colouring node limit')
        if not remaining:
            return list(colours)
        forbidden = {v: {colours[w] for w in adj[v] if colours[w] >= 0}
                     for v in remaining}
        v = max(remaining, key=lambda w: (len(forbidden[w]), len(adj[w]), -w))
        for c in range(min(5, used + 1)):
            if c in forbidden[v]:
                continue
            colours[v] = c
            result = visit(remaining - {v}, max(used, c + 1))
            if result is not None:
                return result
        colours[v] = -1
        return None

    try:
        answer = visit(set(range(n)) - set(initial_clique), len(initial_clique))
        return answer, nodes, 'sat' if answer is not None else 'unsat'
    except TimeoutError:
        return None, nodes, 'unknown'


def inspect(data, all_cores=False, node_limit=100000):
    n, q = data['size'], data['doubled_period']
    assert q >= 5 and q % 2 == 1
    pairs = list(combinations(range(n), 2))
    values = data['times']
    assert len(values) == len(pairs)
    assert all(type(t) is int and 0 <= t < q for t in values)
    times = dict(zip(pairs, values))
    positive, negative = [0] * n, [0] * n
    for (i, j), t in times.items():
        p, m = (i, j) if t % 2 == 0 else (j, i)
        positive[p] |= 1 << t
        negative[m] |= 1 << t
    for i, j, k in combinations(range(n), 3):
        a, b, c = times[i, j], times[i, k], times[j, k]
        assert min(a, c) <= b <= max(a, c)
        assert abs(a - c) >= 2
        assert abs(a - b) <= q - 2 and abs(b - c) <= q - 2
    for p, m in zip(positive, negative):
        assert p & m == 0
        for support in (p, m):
            assert all(not (support >> t & 1 and support >> ((t + 1) % q) & 1)
                       for t in range(q))
    reports = []
    for core in combinations(range(q), 5):
        gaps = [(core[(i + 1) % 5] - core[i]) % q for i in range(5)]
        if any(gap % 2 == 0 for gap in gaps):
            continue
        matching = [((core[i] + d) % q, (core[i] + d + 1) % q)
                    for i, gap in enumerate(gaps) for d in range(1, gap, 2)]
        assert sorted(list(core) + [v for e in matching for v in e]) == list(range(q))
        adj = [set() for _ in range(n)]
        for (i, j), t in times.items():
            if t in core:
                adj[i].add(j)
                adj[j].add(i)
        bits = []
        for p, m in zip(positive, negative):
            word = []
            for a, b in matching:
                choices = [endpoint for endpoint in (a, b)
                           if not (m >> endpoint & 1)
                           and (p & ((1 << a) | (1 << b))) in (0, 1 << endpoint)]
                assert choices
                word.append(int(choices[0] == b))
            bits.append(word)
        assert all(bits[i] != bits[j] for i, j in pairs if times[i, j] not in core)
        buckets = {}
        for v, word in enumerate(bits):
            buckets.setdefault(tuple(word), []).append(v)
        clique = max(buckets.values(), key=len, default=[])
        colours, nodes, status = five_colouring(adj, node_limit, clique)
        result = dict(core=core, status=status, nodes=nodes)
        if len(clique) > 5:
            result['six_clique'] = clique[:6]
        if colours is not None:
            assert all(colours[i] != colours[j] for i, j in pairs if times[i, j] in core)
            codes = [(c, *word) for c, word in zip(colours, bits)]
            assert len(set(codes)) == n
            assert n <= 5 * 2 ** len(matching)
            result.update(colours=colours, matching=matching, bits=bits,
                          code_count=len(set(codes)), capacity=5 * 2 ** len(matching))
        reports.append(result)
        if colours is not None and not all_cores:
            break
    return dict(size=n, doubled_period=q, successful=sum(r['status'] == 'sat' for r in reports),
                unknown=sum(r['status'] == 'unknown' for r in reports), results=reports)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--all-cores', action='store_true')
    parser.add_argument('--node-limit', type=int, default=100000)
    args = parser.parse_args()
    report = inspect(json.loads(args.input.read_text(encoding='utf-8')),
                     args.all_cores, args.node_limit)
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({k: v for k, v in report.items() if k != 'results'}))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must remain enabled')
    main()

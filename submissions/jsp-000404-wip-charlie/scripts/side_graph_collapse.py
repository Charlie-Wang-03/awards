"""Exact two-SAT audit of side-graph collapse colourings.

This tests a sufficient restriction, not the original geometric theorem or a
universal existence claim. No external solver or floating-point operations.
"""
import argparse
import json
from collections import deque
from itertools import combinations
from pathlib import Path


def solve_two_sat(n, clauses):
    # Literal 2*v+b means vertex v has colour b.
    graph = [[] for _ in range(2*n)]
    for index, clause in enumerate(clauses):
        assert 1 <= len(clause) <= 2
        a, b = (clause*2)[:2] if len(clause) == 1 else clause
        graph[a ^ 1].append((b, index))
        graph[b ^ 1].append((a, index))

    def path(start, stop):
        previous = {start: None}
        queue = deque([start])
        while queue:
            v = queue.popleft()
            if v == stop:
                result = []
                while previous[v] is not None:
                    u, index = previous[v]
                    result.append([u, v, index])
                    v = u
                return result[::-1]
            for w, index in graph[v]:
                if w not in previous:
                    previous[w] = (v, index)
                    queue.append(w)
        return None

    # Small exact implication-closure solver. Every rejection includes two
    # implication paths, and every accepted total assignment is checked.
    for v in range(n):
        forward = path(2*v, 2*v+1)
        if forward is not None:
            backward = path(2*v+1, 2*v)
            if backward is not None:
                return None, {'vertex': v, 'forward': forward, 'backward': backward}
    chosen = set()
    for v in range(n):
        if 2*v in chosen or 2*v+1 in chosen:
            continue
        for bit in (0, 1):
            closure = set(chosen)
            queue = [2*v+bit]
            while queue:
                literal = queue.pop()
                if literal not in closure:
                    closure.add(literal)
                    queue.extend(w for w, _ in graph[literal])
            if all((literal ^ 1) not in closure for literal in closure):
                chosen = closure
                break
        else:
            raise AssertionError('No contradictory component, but extension failed')
    colours = [int(2*v+1 in chosen) for v in range(n)]
    assert all(any(colours[literal//2] == literal % 2 for literal in clause)
               for clause in clauses)
    return colours, None


def inspect(record, include_formula=False):
    n, q = record['size'], record['doubled_period']
    assert q >= 7 and q % 2 == 1
    pairs = list(combinations(range(n), 2))
    assert len(record['times']) == len(pairs)
    times = dict(zip(pairs, record['times']))
    assert all(type(t) is int and 0 <= t < q for t in times.values())
    triangles = list(combinations(range(n), 3))
    for i, j, k in triangles:
        a, b, c = times[i,j], times[i,k], times[j,k]
        assert min(a,c) <= b <= max(a,c) and abs(a-c) >= 2
        assert abs(a-b) <= q-2 and abs(b-c) <= q-2
    results = []
    for cut in range(q):
        active = {}
        for (a,b), t in times.items():
            if (t-cut-1) % q == 0:
                sign = ((t-cut-1)//q) % 2
                for vertex, bit in ((a,sign), (b,1-sign)):
                    assert active.get(vertex, bit) == bit
                    active[vertex] = bit
        def contract(t):
            period, residue = divmod(t-cut, q)
            return period*(q-2)+max(0, residue-2)
        bad = []
        for i, j, k in triangles:
            a, b, c = (contract(times[p]) for p in ((i,j),(i,k),(j,k)))
            if abs(a-c) < 2 or abs(a-b) > q-4 or abs(b-c) > q-4:
                bad.append((i,j,k))
        for side, phases in (('left', {0,1}), ('right', {3,4})):
            edges = {p for p,t in times.items() if not any(v in active for v in p)
                     and (t-cut+1) % q in phases}
            clauses, sources = [], []
            def add(clause, source):
                clauses.append(clause)
                sources.append(source)
            for v, bit in active.items():
                add([2*v+bit], ['active', v, bit])
            for a, b in sorted(edges):
                add([2*a, 2*b], ['side-edge', a, b])
                add([2*a+1, 2*b+1], ['side-edge', a, b])
            for tri in bad:
                idle = [v for v in tri if v not in active]
                if len(idle) == 3:
                    assert any(p in edges for p in combinations(tri,2))
                    continue
                for forbidden in (0,1):
                    if any(active[v] != forbidden for v in tri if v in active):
                        continue
                    # No all-active monochromatic bad triple is possible.
                    assert idle
                    add([2*v+1-forbidden for v in idle], ['triangle', *tri, forbidden])
            colours, contradiction = solve_two_sat(n, clauses)
            if colours is not None:
                assert all(colours[v] == bit for v,bit in active.items())
                assert all(colours[a] != colours[b] for a,b in edges)
                assert all(len({colours[v] for v in tri}) == 2 for tri in bad)
            results.append({'cut': cut, 'side': side, 'colours': colours,
                            'clauses': len(clauses), 'contradiction': contradiction,
                            'path_sources': None if contradiction is None else
                            [sources[e[2]] for direction in ('forward','backward')
                             for e in contradiction[direction]]})
            if include_formula:
                results[-1]['formula'] = clauses
                results[-1]['sources'] = sources
    return {'size': n, 'period': q, 'successful':
            [[r['cut'],r['side']] for r in results if r['colours'] is not None],
            'results': results}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without Python -O')
    parser = argparse.ArgumentParser()
    parser.add_argument('input', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    report = inspect(json.loads(args.input.read_text()))
    if args.output:
        args.output.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k != 'results'}))

"""Exact rational check of two disjoint optimal cycles from actual planar points.

This refutes a proposed common-event anchor; it is not a Lean theorem and does
not refute the original angle bound. No discovery script or solver is imported.
"""
import json
from fractions import Fraction
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def main():
    data = json.loads((ROOT/'verification/critical-cycle-separation-20261202/certificate.json').read_text())
    points = json.loads((ROOT/data['source']).read_text())['points']
    n = len(points)
    assert n == data['size'] == 20
    assert len(set(map(tuple, points))) == n
    for a,b,c in combinations(points,3):
        assert (b[0]-a[0])*(c[1]-a[1]) != (b[1]-a[1])*(c[0]-a[0])
    scale = 1 + 2*max(abs(y) for _,y in points)
    rotated = [(scale*x+y, -x+scale*y) for x,y in points]
    order = sorted(range(n), key=lambda i:rotated[i][0])
    assert order == data['order']
    points = [rotated[i] for i in order]
    assert len({x for x,_ in points}) == n
    pairs = list(combinations(range(n),2))
    slope = [Fraction(points[j][1]-points[i][1],points[j][0]-points[i][0]) for i,j in pairs]
    arcs = []
    for v in range(n):
        incident = sorted((e for e,p in enumerate(pairs) if v in p), key=lambda e:slope[e])
        assert len({slope[e] for e in incident}) == n-1
        for j,u in enumerate(incident):
            w = incident[(j+1) % len(incident)]
            wrap = int(j+1 == len(incident))
            same = (pairs[u][0] == v) == (pairs[w][0] == v)
            arcs.append((u,w,wrap,int(same if wrap else not same)))
    potential, q = data['distance'], data['q']
    assert q == 9 and len(potential) == len(pairs)
    assert all(type(h) is int for h in potential)
    assert all(potential[v]-potential[u]+q*m >= 2*d for u,v,m,d in arcs)
    vertex_sets, lengths = [], []
    for cycle in (data['cycle'], data['second']):
        assert cycle and all(type(e) is int and 0 <= e < len(arcs) for e in cycle)
        vertices = [arcs[e][0] for e in cycle]
        assert len(set(vertices)) == len(vertices)
        assert all(arcs[cycle[j]][1] == arcs[cycle[(j+1)%len(cycle)]][0]
                   for j in range(len(cycle)))
        assert all(potential[arcs[e][1]]-potential[arcs[e][0]]+q*arcs[e][2]
                   == 2*arcs[e][3] for e in cycle)
        assert sum(arcs[e][2] for e in cycle) == 2
        assert sum(arcs[e][3] for e in cycle) == 9
        vertex_sets.append(set(vertices)); lengths.append(len(cycle))
    assert not vertex_sets[0].intersection(vertex_sets[1])
    assert lengths == [9,37]
    print('PASS: actual 20-point order; feasible doubled period 9; two disjoint tight')
    print('simple cycles of lengths 9 and 37, each winding 2 and total unit delay 9.')
    print('The optimum is 9/2; no single crossing event lies on every critical cycle.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must remain enabled')
    main()

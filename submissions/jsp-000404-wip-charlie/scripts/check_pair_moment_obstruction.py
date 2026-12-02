"""Exact feasible relaxation and negative square; standard library only.

This checks an obstruction to a specified finite relaxation, not an actual
coherent row family or a counterexample to the original geometry problem.
"""
import json
import gzip
import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def check(psd=False):
    folder = ROOT/('verification/psd-moment-obstruction-20261202' if psd else
                   'verification/pair-moment-obstruction-20261202')
    data = json.loads((folder/'moments.json').read_text())
    square = None if psd else json.loads((folder/'negative-square.json').read_text())
    q, length, target = data['period'], data['length'], data['target']
    assert (q,length,target,data['complements']) == (15,12,86,True)
    full = (1 << q)-1
    rows = []
    for holes in range(1 << q):
        if holes.bit_count() % 2 != 1:
            continue
        if any(holes >> t & 1 and holes >> ((t+1)%q) & 1 for t in range(q)):
            continue
        occupied = [t for t in range(q) if not holes >> t & 1]
        p = sum(1 << t for k,t in enumerate(occupied) if k % 2 == 0)
        m = full ^ holes ^ p
        rows.extend(((p,m),(m,p)))
    index = {row:i for i,row in enumerate(rows)}
    assert len(rows) == len(index) == 1366
    active = [i for i,(p,m) in enumerate(rows) if (p|m).bit_count() == length]
    assert len(active) == 550
    rotate = lambda v,s: ((v << s) | (v >> (q-s))) & full
    reflect = lambda v: sum((v >> t & 1) << ((-t)%q) for t in range(q))
    transforms = []
    for reflection,flip,s in product((False,True),(False,True),range(q)):
        tr = {}
        for i in active:
            p,m = rows[i]
            if reflection: p,m = reflect(p),reflect(m)
            if flip: p,m = m,p
            tr[i] = index[rotate(p,s),rotate(m,s)]
        transforms.append(tr)
    x, y = {}, {}
    denominator = data.get('denominator',10)
    def put(table,key,value):
        number = denominator*Fraction(value)
        assert number.denominator == 1 and 0 <= number <= denominator
        number = int(number)
        assert key not in table or table[key] == number
        table[key] = number
    for i,value in data['row_moments']:
        for tr in transforms: put(x,tr[i],value)
    for (i,j),value in data['pair_moments']:
        for tr in transforms: put(y,tuple(sorted((tr[i],tr[j]))),value)
    x = defaultdict(int,x)
    y = defaultdict(int,y)
    for i in active:
        y[i,i] = x[i]
    def pair(i,j): return y[min(i,j),max(i,j)]
    constraints = {}
    for i,j in combinations(active,2):
        value = pair(i,j)
        assert 0 <= value <= min(x[i],x[j])
        assert x[i]+x[j]-denominator <= value
        p,m = rows[i]
        a,b = rows[j]
        if not (p&b | m&a):
            assert value == 0
            constraints[i,j] = 1
    for raw in data['cores']:
        core = tuple(raw)
        assert len(set(core)) == len(core) and set(core) <= set(active)
        constraints[core] = len(core)-1
    for w in data['cover_words']:
        assert 0 <= w <= full
        support = tuple(i for i in active if w&rows[i][0] == rows[i][0] and not w&rows[i][1])
        if support: constraints[support] = 1
    # Explicitly complete the system under symmetry. The original positive
    # cover-word list was not reflection-closed, although its rows were.
    original_constraint_count = len(constraints)
    pending = list(constraints.items())
    while pending:
        support,bound = pending.pop()
        for tr in (transforms[1],transforms[q],transforms[2*q]):
            mapped = tuple(sorted(tr[j] for j in support))
            if mapped not in constraints or constraints[mapped] > bound:
                constraints[mapped] = bound
                pending.append((mapped,bound))
    # Closure justifies checking conditional inequalities at one row per orbit.
    for support,bound in constraints.items():
        for tr in (transforms[1],transforms[q],transforms[2*q]):
            mapped = tuple(sorted(tr[j] for j in support))
            assert mapped in constraints and constraints[mapped] <= bound, (support,bound,mapped,constraints.get(mapped))
    assert sum(x[i] for i in active) == denominator*target
    for i in active:
        assert sum(pair(i,j) for j in active if i != j) == (target-1)*x[i]
    representatives = sorted({min(tr[i] for tr in transforms) for i in active})
    # Check all base and selected/unselected-row conditional inequalities.
    for support,bound in constraints.items():
        total = sum(x[j] for j in support)
        assert total <= denominator*bound
        for i in representatives:
            conditional = sum(pair(i,j) for j in support)
            assert conditional <= bound*x[i]
            assert total-conditional <= bound*(denominator-x[i])
    if psd:
        with gzip.open(folder/'gram.json.gz','rt',encoding='utf-8') as f:
            gram = json.load(f)
        lower = gram['lower']
        scale = gram['denominator']
        assert isinstance(scale,int) and scale > 0 and len(lower) == len(active)
        assert all(len(row) == i+1 and all(isinstance(v,int) for v in row)
                   for i,row in enumerate(lower))
        diagonal,off = [0]*len(active),[0]*len(active)
        scale_squared = scale*scale
        for i in range(len(active)):
            for j in range(i+1):
                dot = sum(u*v for u,v in zip(lower[i],lower[j]))
                residual = pair(active[i],active[j])*scale_squared-dot*denominator
                if i == j:
                    diagonal[i] = residual
                else:
                    off[i] += abs(residual)
                    off[j] += abs(residual)
        margin = min(diag-radius for diag,radius in zip(diagonal,off))
        assert margin > 0
        print(json.dumps(dict(status='PASS',period=q,target=target,denominator=denominator,
                              base_constraints=len(constraints),row_orbits=len(representatives),
                              positive_residual_margin_numerator=margin,
                              residual_denominator=denominator*scale_squared,
                              scope='Exact feasible PSD relaxation; not an actual coherent family')))
        return
    z = square['integer_vector']
    assert len(z) == len(active)+1 and all(isinstance(v,int) for v in z)
    value = denominator*z[0]**2
    for k,i in enumerate(active,1):
        value += (z[k]**2+2*z[0]*z[k])*x[i]
    for (k,i),(l,j) in combinations(enumerate(active,1),2):
        value += 2*z[k]*z[l]*pair(i,j)
    assert value == square['ten_times_quadratic_form'] == -4776340
    assert value < 0
    print(json.dumps(dict(status='PASS',period=q,target=target,denominator=denominator,
                          base_constraints=len(constraints),row_orbits=len(representatives),
                          original_base_constraints=original_constraint_count,
                          negative_square_numerator=value,
                          scope='Relaxation obstruction only; not an original counterexample')))


if __name__ == '__main__':
    if not __debug__: raise RuntimeError('Assertions must remain enabled.')
    parser = argparse.ArgumentParser()
    parser.add_argument('--psd',action='store_true')
    check(parser.parse_args().psd)

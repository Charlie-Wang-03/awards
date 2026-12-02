"""Independently check a finite coherent hole-profile bound and its RUP proof.

Standard library only. This does not assert a general rank-profile theorem
or provide Lean verification of this new finite refinement.
"""
import argparse
from fractions import Fraction
from functools import lru_cache
import hashlib
import gzip
from itertools import combinations, permutations, product
import json
from math import gcd, lcm
from pathlib import Path
from check_eleven_phase_capacity import check_lrat, read_cnf, require


class TextInput:
    """Read a plain or gzipped certificate without creating temporary files."""
    def __init__(self,path):
        self.path = path

    def read_text(self,encoding='utf-8'):
        data = self.path.read_bytes()
        if self.path.suffix=='.gz': data = gzip.decompress(data)
        return data.decode(encoding)


def check(q,length,target,cover_path,cnf_path,lrat_path):
    require(q>=5 and q%2==1 and 0<length<q and length%2==0, 'Invalid row parameters')
    full = (1<<q)-1
    rows = []
    for mask in range(1<<q):
        if mask.bit_count()%2!=1: continue
        if any(mask>>i&1 and mask>>((i+1)%q)&1 for i in range(q)): continue
        occupied = [i for i in range(q) if not mask>>i&1]
        p = sum(1<<v for i,v in enumerate(occupied) if i%2==0)
        n = full^mask^p
        rows.extend(((p,n),(n,p)))
    # Independent three-symbol recursion checks catalog completeness.
    found = set()
    def triple(a,b,c):
        return a!=b and c!=b if b>=0 else {a,c}=={0,1}
    def visit(prefix):
        if len(prefix)==q:
            if triple(prefix[-2],prefix[-1],prefix[0]) and triple(prefix[-1],prefix[0],prefix[1]):
                found.add((sum(1<<i for i,b in enumerate(prefix) if b==1),
                           sum(1<<i for i,b in enumerate(prefix) if b==0)))
            return
        for b in (-1,0,1):
            if len(prefix)<2 or triple(prefix[-2],prefix[-1],b): visit((*prefix,b))
    visit(())
    require(found==set(rows) and len(found)==len(rows), 'Incomplete or duplicate catalog')
    active = {i for i,(p,n) in enumerate(rows) if (p|n).bit_count()==length}
    @lru_cache(None)
    def shared(i,j):
        return frozenset(t for t in range(q)
                         if (rows[i][0]&rows[j][1]|rows[i][1]&rows[j][0])>>t&1)
    @lru_cache(None)
    def tuples(tri):
        edges = tuple(combinations(tri,2))
        allowed = []
        for values in product(*(shared(*p) for p in edges)):
            times = dict(zip(edges,values))
            before = {}
            for (a,b),t in times.items():
                before[a,b] = bool(rows[a][0]>>t&1)==(t%2==0)
                before[b,a] = not before[a,b]
            for a,b,c in permutations(tri):
                if before[a,b] and before[b,c] and before[a,c]:
                    x,y,z = (times[tuple(sorted(p))] for p in ((a,b),(a,c),(b,c)))
                    if min(x,z)<=y<=max(x,z): allowed.append(values)
                    break
        return tuple(allowed)
    def conflict(core):
        domains = {p:shared(*p) for p in combinations(core,2)}
        if any(not d for d in domains.values()): return True
        while True:
            changed = False
            for tri in combinations(core,3):
                edges = tuple(combinations(tri,2))
                allowed = [v for v in tuples(tri) if all(t in domains[p] for t,p in zip(v,edges))]
                if not allowed: return True
                for k,p in enumerate(edges):
                    narrowed = frozenset(v[k] for v in allowed)
                    if narrowed!=domains[p]: domains[p]=narrowed; changed=True
            if not changed: return False
    variables,clauses = read_cnf(TextInput(cnf_path))
    structural,geometric = [],[]
    for clause in clauses:
        if clause and all(-len(rows)<=lit<0 for lit in clause):
            core = tuple(sorted(-lit-1 for lit in clause))
            require(len(core)>=2 and len(set(core))==len(core) and set(core)<=active,
                    'Invalid row-conflict clause')
            require(conflict(core), f'Unverified row conflict {core}')
            geometric.append(core)
        else:
            structural.append(clause)
    data = json.loads(cover_path.read_text())
    require(data['period']==q, 'Wrong cover period')
    rational = {}
    for entry in data['weights']:
        for v in (entry['representative'],full^entry['representative']):
            for shift in range(q):
                w = ((v<<shift)|(v>>(q-shift)))&full
                weight = Fraction(entry['weight'])
                require(weight>0 and (w not in rational or rational[w]==weight), 'Invalid weight')
                rational[w] = weight
    rational = {w:v for w,v in rational.items()
                if any(w&rows[i][0]==rows[i][0] and not w&rows[i][1] for i in active)}
    scale = lcm(*(v.denominator for v in rational.values()))
    weights = {w:int(scale*v) for w,v in rational.items()}
    divisor = gcd(*weights.values())
    require(scale%divisor==0, 'Nonintegral row unit')
    weights = {w:v//divisor for w,v in weights.items()}
    unit = scale//divisor
    require(all(sum(v for w,v in weights.items() if w&rows[i][0]==rows[i][0] and not w&rows[i][1])==unit
                for i in active), 'Incorrect exact row weight')
    budget = sum(weights.values())-unit*target
    require(budget>=0, 'Negative missing-weight budget')
    expected,inputs = [],[]
    nv = len(rows)+1
    for w,v in sorted(weights.items()):
        expected.append([nv,*[i+1 for i in sorted(active)
                              if w&rows[i][0]==rows[i][0] and not w&rows[i][1]]])
        inputs.extend([nv]*v)
        nv += 1
    offset,width = nv,budget+1
    for i,lit in enumerate(inputs):
        for j in range(width):
            current = offset+width*i+j
            if i: expected.append([-(current-width),current])
            if j==0: expected.append([-lit,current])
            elif i: expected.append([-lit,-(current-width-1),current])
    expected.append([-(offset+width*len(inputs)-1)])
    require(structural==expected and variables==offset+width*len(inputs)-1,
            'Counter or cover clauses differ from the mathematical model')
    proof = check_lrat(TextInput(lrat_path),variables,clauses)
    return dict(period=q,length=length,holes=q-length,excluded_size=target,
                catalog=len(rows),active=len(active),unit=unit,total_weight=sum(weights.values()),
                missing_budget=budget,geometric_clauses=len(geometric),
                variables=variables,clauses=len(clauses),rup=proof,
                scope='Independent finite certificate; no general theorem or Lean acceptance',
                sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest()
                        for p in (cover_path,cnf_path,lrat_path)})


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('period','length','target'): parser.add_argument('--'+name,type=int,required=True)
    for name in ('cover','cnf','lrat','output'): parser.add_argument('--'+name,type=Path,required=True)
    args = parser.parse_args()
    report = check(args.period,args.length,args.target,args.cover,args.cnf,args.lrat)
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)

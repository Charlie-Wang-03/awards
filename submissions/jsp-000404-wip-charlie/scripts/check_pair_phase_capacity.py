"""Independently replay integer conditional-capacity certificates.

Only the standard library is used. Each geometric premise, symmetry, and
integer dual bound is checked. This is not Lean kernel verification.
All learned exclusions are conditional on a coherent family of exactly 86.
"""
import argparse
from fractions import Fraction
from functools import lru_cache
import hashlib
import gzip
from itertools import combinations, permutations, product
import json
from math import gcd,lcm
from pathlib import Path
import time
from check_eleven_phase_capacity import read_cnf,check_lrat


class TextInput:
    def __init__(self,path):self.path=Path(path)
    def read_text(self,encoding='utf-8'):
        raw=self.path.read_bytes()
        if self.path.suffix=='.gz':raw=gzip.decompress(raw)
        return raw.decode(encoding)


def check(path,cnf=None,lrat=None,cover=None):
    started=time.monotonic()
    q,target=15,86
    full=(1<<q)-1
    rows=[]
    for holes in range(1<<q):
        if holes.bit_count()%2!=1:continue
        if any(holes>>t&1 and holes>>((t+1)%q)&1 for t in range(q)):continue
        occupied=[t for t in range(q) if not holes>>t&1]
        p=sum(1<<t for i,t in enumerate(occupied) if i%2==0)
        rows.extend(((p,full^holes^p),(full^holes^p,p)))
    assert len(rows)==len(set(rows))==1366
    active=tuple(i for i,(p,m) in enumerate(rows) if (p|m).bit_count()==12)
    assert len(active)==550
    active_set=set(active);index={r:i for i,r in enumerate(rows)}
    position={v:i for i,v in enumerate(active)}
    outer={}
    edges=((0,1),(0,2),(1,2))
    for order in permutations(range(3)):
        rank={v:i for i,v in enumerate(order)}
        directions=tuple(rank[a]<rank[b] for a,b in edges)
        outer[directions]=edges.index(tuple(sorted((order[0],order[2]))))
    def coherent(values,directions):
        edge=outer.get(tuple(directions))
        if edge is None:return False
        ends=[values[i] for i in range(3) if i!=edge]
        return min(ends)<=values[edge]<=max(ends)
    # Exhaustively verify the three symmetry generators on abstract triangles.
    # A transformed occupied bit is unchanged except under complementation;
    # untwisting changes its direction by the parity difference of its phase.
    for values in product(range(q),repeat=3):
        for directions in product((False,True),repeat=3):
            original=coherent(values,directions)
            for kind in range(3):
                new=tuple((t+1)%q if kind==0 else (-t)%q if kind==1 else t for t in values)
                moved=tuple(d^bool((t%2)^(u%2))^(kind==2)
                            for d,t,u in zip(directions,values,new))
                assert coherent(new,moved)==original
    rotate=lambda v,s:((v<<s)|(v>>(q-s)))&full
    reflect=lambda v:sum((v>>t&1)<<((-t)%q) for t in range(q))
    transforms=[]
    for reflection,flip,shift in product((False,True),(False,True),range(q)):
        tr={}
        for i in active:
            p,m=rows[i]
            if reflection:p,m=reflect(p),reflect(m)
            if flip:p,m=m,p
            tr[i]=index[rotate(p,shift),rotate(m,shift)]
        assert set(tr.values())==active_set
        transforms.append(tr)
    @lru_cache(None)
    def shared(i,j):
        p,m=rows[i];a,b=rows[j]
        return tuple(t for t in range(q) if (p&b|m&a)>>t&1)
    @lru_cache(120000)
    def triangle_values(tri):
        pairs=tuple(combinations(tri,2));result=[]
        for values in product(*(shared(*p) for p in pairs)):
            directions=tuple(bool(rows[i][0]>>t&1)==(t%2==0)
                             for (i,j),t in zip(pairs,values))
            if coherent(values,directions):result.append(values)
        return tuple(result)
    def core_conflict(core):
        domains={p:set(shared(*p)) for p in combinations(core,2)}
        if any(not d for d in domains.values()):return True
        while True:
            changed=False
            for tri in combinations(core,3):
                pairs=tuple(combinations(tri,2))
                choices=[v for v in triangle_values(tri)
                         if all(t in domains[p] for t,p in zip(v,pairs))]
                if not choices:return True
                for k,p in enumerate(pairs):
                    narrowed={v[k] for v in choices}
                    if narrowed!=domains[p]:domains[p]=narrowed;changed=True
            if not changed:return False
    def phase_bounds(i,j,phase):
        bounds=[(0,1)]*len(active)
        bounds[position[i]]=bounds[position[j]]=(1,1)
        for k in active:
            if k in (i,j):continue
            tri=tuple(sorted((i,j,k)))
            edge=tuple(combinations(tri,2)).index((i,j))
            if not any(v[edge]==phase for v in triangle_values(tri)):
                bounds[position[k]]=(0,0)
        return bounds
    constraints={};loaded=set();hashes={};counts={'pair_steps':0,'row_steps':0,'dual_bounds':0}
    def dual(proof,bounds):
        scale=proof['scale']
        assert isinstance(scale,int) and scale>0
        items=list(constraints.items());totals=[0]*len(active);bound=0;used=set()
        for entry,weight in proof['weights']:
            assert isinstance(entry,int) and 0<=entry<len(items) and entry not in used
            assert isinstance(weight,int) and weight>0
            used.add(entry);support,rhs=items[entry];bound+=weight*rhs
            for v in support:totals[position[v]]+=weight
        for covered,(lo,hi) in zip(totals,bounds):
            residual=scale-covered
            bound+=residual*(hi if residual>=0 else lo)
        assert bound==proof['bound_numerator'] and bound<target*scale
        counts['dual_bounds']+=1
    def replay(file):
        file=Path(file).resolve()
        assert file not in loaded
        loaded.add(file);raw=file.read_bytes();hashes[str(file)]=hashlib.sha256(raw).hexdigest()
        data=json.loads(gzip.decompress(raw) if file.suffix=='.gz' else raw)
        if data.get('prior'):replay(data['prior'])
        base=[(tuple(s),b) for s,b in data['base_constraints']]
        assert len(base)==len({s for s,b in base})
        if not constraints:
            for support,rhs in base:
                assert tuple(sorted(set(support)))==support and set(support)<=active_set
                assert len(support)>=2 and isinstance(rhs,int)
                if rhs==1:
                    p=m=0
                    for v in support:p|=rows[v][0];m|=rows[v][1]
                    assert not p&m # All rows extend to the same full word.
                else:
                    assert rhs==len(support)-1 and core_conflict(support)
                constraints[support]=rhs
            # Check closure, rather than presuming it from the catalog.
            for support,rhs in base:
                for tr in (transforms[1],transforms[q],transforms[2*q]):
                    assert constraints[tuple(sorted(tr[v] for v in support))]<=rhs
            print({'base_constraints_verified':len(base)},flush=True)
        assert list(constraints.items())==base
        for step in data['steps']:
            i,j=step['pair']
            assert i<j and i in active_set and j in active_set
            proofs=step['phase_proofs']
            assert sorted(p['phase'] for p in proofs)==list(shared(i,j)) and proofs
            for proof in proofs:dual(proof,phase_bounds(i,j,proof['phase']))
            for tr in transforms:constraints[tuple(sorted((tr[i],tr[j])))]=1
            counts['pair_steps']+=1
            if counts['pair_steps']%20==0:print(dict(counts,seconds=time.monotonic()-started),flush=True)
        for support in data.get('extra_packings',[]):
            support=tuple(support)
            assert tuple(sorted(set(support)))==support and set(support)<=active_set
            assert len(support)>1 and support not in constraints
            p=m=0
            for v in support:p|=rows[v][0];m|=rows[v][1]
            assert not p&m
            constraints[support]=1
        for step in data.get('row_steps',[]):
            anchor=step['anchor'];assert anchor in active_set
            bounds=[(0,1)]*len(active);bounds[position[anchor]]=(1,1)
            dual(step['proof'],bounds)
            for tr in transforms:constraints[tr[anchor],]=0
            counts['row_steps']+=1
        if data.get('global_proof'):dual(data['global_proof'],[(0,1)]*len(active))
        return bool(data.get('global_proof'))
    closed=replay(path)
    sat_report=None
    if cnf is not None:
        assert lrat is not None and cover is not None
        variables,clauses=read_cnf(TextInput(cnf))
        structural=[];geometric=0
        for clause in clauses:
            if clause and all(-len(rows)<=v<0 for v in clause):
                support=tuple(sorted(-v-1 for v in clause))
                assert len(set(support))==len(support) and set(support)<=active_set
                assert constraints[support]<=len(support)-1
                geometric+=1
            else:structural.append(clause)
        source=json.loads(cover.read_text());assert source['period']==q
        rational={}
        for entry in source['weights']:
            rep=entry['representative']
            if (rep^rotate(rep,1)).bit_count()!=12:continue
            weight=Fraction(entry['weight']);assert weight>0
            for v in (rep,full^rep):
                for shift in range(q):
                    word=rotate(v,shift)
                    assert word not in rational or rational[word]==weight
                    rational[word]=weight
        scale=lcm(*(w.denominator for w in rational.values()))
        weights={w:int(scale*v) for w,v in rational.items()}
        divisor=gcd(*weights.values());assert scale%divisor==0
        weights={w:v//divisor for w,v in weights.items()};unit=scale//divisor
        assert all(sum(v for w,v in weights.items()
                       if w&rows[i][0]==rows[i][0] and not w&rows[i][1])==unit for i in active)
        budget=sum(weights.values())-unit*target;assert budget>=0
        nv=len(rows)+1;inputs=[];expected=[]
        for word,weight in sorted(weights.items()):
            touch=[i+1 for i in active if word&rows[i][0]==rows[i][0] and not word&rows[i][1]]
            assert touch
            expected.append([nv,*touch]);inputs.extend([nv]*weight);nv+=1
        offset,width=nv,budget+1
        for i,lit in enumerate(inputs):
            for j in range(width):
                current=offset+width*i+j
                if i:expected.append([-(current-width),current])
                if j==0:expected.append([-lit,current])
                elif i:expected.append([-lit,-(current-width-1),current])
        expected.append([-(offset+width*len(inputs)-1)])
        assert structural==expected and variables==offset+width*len(inputs)-1
        print({'structural_clauses_verified':len(structural),'valid_geometric_clauses':geometric},flush=True)
        sat_report=dict(variables=variables,clauses=len(clauses),unit=unit,budget=budget,
                        rup=check_lrat(TextInput(lrat),variables,clauses))
        for file in (cnf,lrat,cover):hashes[str(file)]=hashlib.sha256(file.read_bytes()).hexdigest()
        closed=True
    report=dict(status='PASS',excludes_86=closed,**counts,seconds=time.monotonic()-started,
                sat=sat_report,sha256=hashes,scope='Independent finite certificate replay; not Lean kernel verification')
    print(json.dumps(report),flush=True)
    return report


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must remain enabled')
    parser=argparse.ArgumentParser();parser.add_argument('certificate',type=Path)
    parser.add_argument('--output',type=Path)
    for name in ('cnf','lrat','cover'):parser.add_argument('--'+name,type=Path)
    args=parser.parse_args();report=check(args.certificate,args.cnf,args.lrat,args.cover)
    if args.output:args.output.write_text(json.dumps(report,indent=2)+'\n')

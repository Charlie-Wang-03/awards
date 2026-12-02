"""Independent integer verification of the all-phase uniform-height obstruction.

No imports from discovery scripts, solvers, or numerical libraries. Reconstruct
adjacent swaps, calculate idle heights from actual permutation inversions, and
check all 144 height-uniform colourings directly against contracted triangle gaps.
"""
import json
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BUNDLE = ROOT / 'verification/idle-height-obstruction-20261202'


def check(record):
    n, q = record['size'], record['doubled_period']
    pairs = list(combinations(range(n), 2))
    assert len(record['times']) == len(pairs)
    assert all(type(t) is int and 0 <= t < q for t in record['times'])
    times = dict(zip(pairs, record['times']))
    triangles = list(combinations(range(n), 3))
    for i, j, k in triangles:
        a, b, c = times[i,j], times[i,k], times[j,k]
        assert min(a,c) <= b <= max(a,c)
        assert abs(a-c) >= 2 and abs(a-b) <= q-2 and abs(b-c) <= q-2
    order = list(range(n)); orders=[]; signs=[[0]*q for _ in range(n)]
    for phase in range(q):
        orders.append(order[:])
        pending = {p for p in pairs if times[p] == phase}
        while pending:
            ready = [p for p in sorted(pending) if order.index(p[0])+1 == order.index(p[1])]
            assert ready, 'No adjacent crossing refinement'
            a,b = ready[0]; position=order.index(a)
            order[position:position+2]=[b,a]
            for v,s in ((a,1),(b,-1)):
                assert signs[v][phase] in (0,s)
                signs[v][phase]=s
            pending.remove((a,b))
    assert order == list(reversed(range(n)))
    for row in signs:
        for t in range(q):
            nextsign=row[(t+1)%q]*(-1 if t==q-1 else 1)
            assert not row[t] or not nextsign or row[t]==nextsign

    def cut_order(cut):
        return orders[cut%q][::(-1 if (cut//q)%2 else 1)]

    report=[]
    for cut in range(q):
        middle=cut+1; start=cut-1
        active={v:int(signs[v][middle%q]*(-1 if (middle//q)%2 else 1)<0)
                for v in range(n) if signs[v][middle%q]}
        initial=cut_order(start); terminal=cut_order(start+5)
        rank={v:i for i,v in enumerate(terminal)}
        height={}
        for v in initial:
            if v not in active:
                height[v]=1+max((h for u,h in height.items() if rank[u]>rank[v]),default=0)
        assert max(height.values(),default=0)<=4
        # Direct monotone contraction of the interval [cut,cut+2].
        def contract(value):
            period,residue=divmod(value-cut,q)
            return period*(q-2)+max(0,residue-2)
        bad=[]
        for tri in triangles:
            i,j,k=tri
            a,b,c=map(contract,(times[i,j],times[i,k],times[j,k]))
            assert min(a,c)<=b<=max(a,c)
            if abs(a-c)<2 or abs(a-b)>q-4 or abs(b-c)>q-4:
                bad.append(tri)
        failures=[]
        for ones in combinations(range(1,5),2):
            colours={**active,**{v:int(h in ones) for v,h in height.items()}}
            failing=[tri for tri in bad if len({colours[v] for v in tri})==1]
            assert failing, f'Six-height rule succeeds at phase {cut}, levels {ones}'
            failures.append({'one_levels':list(ones),'bad_monochromatic_triple':list(failing[0])})
        uniform_failures=[]; uniform_successes=[]
        for mask in range(16):
            colours={**active,**{v:(mask>>(h-1))&1 for v,h in height.items()}}
            failing=[tri for tri in bad if len({colours[v] for v in tri})==1]
            if failing:
                uniform_failures.append({'height_mask':mask,'bad_monochromatic_triple':list(failing[0])})
            else:
                uniform_successes.append({'height_mask':mask,'colours':[colours[v] for v in range(n)]})
        assert len(uniform_failures)==16 and not uniform_successes
        # A positive free-colouring witness is checked against every bad triangle.
        def find_colour(values):
            while True:
                changed=False
                for tri in bad:
                    known={values[v] for v in tri if values[v]>=0}
                    unknown=[v for v in tri if values[v]<0]
                    if not unknown and len(known)==1: return None
                    if len(unknown)==1 and len(known)==1:
                        values[unknown[0]]=1-next(iter(known)); changed=True
                if not changed: break
            if -1 not in values: return values
            vertex=max((v for v in range(n) if values[v]<0),key=lambda v:sum(v in tri for tri in bad))
            for bit in (0,1):
                trial=values[:]; trial[vertex]=bit
                result=find_colour(trial)
                if result is not None: return result
            return None
        colouring=find_colour([0]+[-1]*(n-1))
        if colouring is not None:
            assert all(len({colouring[v] for v in tri})==2 for tri in bad)
        fixed_colouring=find_colour([active.get(v,-1) for v in range(n)])
        if fixed_colouring is not None:
            assert all(fixed_colouring[v]==bit for v,bit in active.items())
            assert all(len({fixed_colouring[v] for v in tri})==2 for tri in bad)
        report.append({'phase':cut,'idle_heights':height,'active_colours':active,
                       'six_failures':failures,'free_colouring':colouring,
                       'middle_fixed_colouring':fixed_colouring,
                       'all_uniform_failures':uniform_failures,'uniform_successes':uniform_successes})
    return {'scope':'Finite uniform-height selection counterexample; not an original planar counterexample',
            'vertices':n,'period':q,'triangles_checked':len(triangles),'failed_prescribed_rules':6*q,
            'failed_all_uniform_rules':16*q,
            'verified_free_colour_phases':[r['phase'] for r in report if r['free_colouring'] is not None],
            'verified_middle_fixed_phases':[r['phase'] for r in report if r['middle_fixed_colouring'] is not None],
            'verified_uniform_height_phases':[r['phase'] for r in report if r['uniform_successes']],
            'phases':report}


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without Python -O')
    result=check(json.loads((BUNDLE/'witness.json').read_text()))
    (BUNDLE/'independent-check.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='phases'}))

"""Check a local-exchange obstruction using matchings and exact Hall witnesses.

Standard library only. No search/solver import and no claim about the original
geometric theorem. Every matching optimum is certified in both directions.
"""
import hashlib
import json
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def check():
    certificate = json.loads((ROOT / 'verification/capacity-core-plateau-20261202/certificate.json').read_text())
    source = ROOT / certificate['source']
    assert certificate['source_hash_normalization'] == 'CRLF to LF'
    source_bytes = source.read_bytes().replace(b'\r\n', b'\n')
    assert hashlib.sha256(source_bytes).hexdigest() == certificate['source_sha256']
    clock = json.loads(source.read_text())
    n, q = clock['size'], clock['doubled_period']
    assert (n,q) == (39,11)
    pairs = list(combinations(range(n),2))
    assert len(clock['times']) == len(pairs)
    times = dict(zip(pairs,clock['times']))
    pos, neg = [set() for _ in range(n)], [set() for _ in range(n)]
    for (a,b),t in times.items():
        assert type(t) is int and 0 <= t < q
        u,v = (a,b) if t%2 == 0 else (b,a)
        pos[u].add(t)
        neg[v].add(t)
    for a,b,c in combinations(range(n),3):
        x,y,z = times[a,b],times[a,c],times[b,c]
        assert min(x,z) <= y <= max(x,z) and abs(x-z) >= 2
        assert abs(x-y) <= q-2 and abs(y-z) <= q-2
    for v in range(n):
        assert not pos[v] & neg[v]
        assert all((x+1)%q not in support for support in (pos[v],neg[v]) for x in support)
    cores = {c for c in combinations(range(q),5)
             if all((c[(i+1)%5]-c[i])%q%2 == 1 for i in range(5))}
    values = {}
    for row in certificate['costs']:
        core = tuple(row['core'])
        assert core in cores and core not in values
        complement = []
        for i,c in enumerate(core):
            gap = (core[(i+1)%5]-c)%q
            complement.extend(((c+d)%q,(c+d+1)%q) for d in range(1,gap,2))
        assert len(complement) == (q-5)//2
        assert {x for pair in complement for x in pair} == set(range(q))-set(core)
        allowed = []
        for v in range(n):
            words = set()
            for bits in product((0,1), repeat=len(complement)):
                selected = {pair[bit] for pair,bit in zip(complement,bits)}
                if not selected & neg[v] and (pos[v]-set(core)) <= selected:
                    words.add(sum(bit*2**j for j,bit in enumerate(bits)))
            assert words
            allowed.append(words)
        assignment = row['assignment']
        assert len(assignment) == n
        loads = [0] * (2**len(complement))
        matched = 0
        for v,w in enumerate(assignment):
            assert type(w) is int
            if w == -1: continue
            assert w in allowed[v]
            loads[w] += 1
            matched += 1
        assert max(loads) <= 5
        deficit = row['deficit']
        assert deficit == n-matched
        wires = row['hall_wires']
        assert len(wires) == len(set(wires)) and all(0 <= v < n for v in wires)
        union = set().union(*(allowed[v] for v in wires)) if wires else set()
        assert union == set(row['hall_words'])
        assert len(wires)-5*len(union) == deficit
        # Matching proves optimum >= matched; this Hall set proves <= matched.
        values[core] = deficit
    assert set(values) == cores and len(cores) == 77
    plateau = {tuple(c) for c in certificate['plateau']}
    assert len(plateau) == 15 and all(values[c] == 3 for c in plateau)
    def adjacent(a,b):
        return len(set(a)-set(b)) == 1
    reached = {min(plateau)}
    while True:
        more = {c for c in plateau if any(adjacent(c,d) for d in reached)}
        if more <= reached: break
        reached |= more
    assert reached == plateau
    boundary = {c for c in cores-plateau if any(adjacent(c,d) for d in plateau)}
    assert len(boundary) == 37 and min(values[c] for c in boundary) == 4
    assert all(values[c] > 3 for c in boundary)
    good = {c for c in cores if values[c] == 0}
    assert len(good) == 10
    assert min(len(set(a)-set(b)) for a in plateau for b in good) == 2
    print('PASS: all 77 exact optima; 15-core deficit-3 plateau; '
          '37 exits have deficit >=4; 10 zero-deficit cores exist.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled; do not use Python -O.')
    check()

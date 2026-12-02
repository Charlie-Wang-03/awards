"""Independently check two capacity-allocation research certificates.

No search, matching implementation, SMT package or Lean claim is used here.
Run with assertions enabled from any working directory.
"""
import json
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def options(clock, core):
    n, q = clock['size'], clock['doubled_period']
    assert q >= 5 and q % 2 == 1
    assert len(clock['times']) == n*(n-1)//2
    times = dict(zip(combinations(range(n), 2), clock['times']))
    assert all(type(t) is int and 0 <= t < q for t in times.values())
    for i, j, k in combinations(range(n), 3):
        a, b, c = times[i,j], times[i,k], times[j,k]
        assert min(a,c) <= b <= max(a,c)
        assert abs(a-c) >= 2 and abs(a-b) <= q-2 and abs(b-c) <= q-2
    assert len(core) == 5 and list(core) == sorted(set(core))
    assert all(0 <= c < q for c in core)
    gaps = [(core[(i+1)%5]-core[i]) % q for i in range(5)]
    assert all(g % 2 == 1 for g in gaps)
    pairs = [((core[i]+d)%q, (core[i]+d+1)%q)
             for i, g in enumerate(gaps) for d in range(1, g, 2)]
    assert sorted(list(core) + [v for pair in pairs for v in pair]) == list(range(q))
    signed = [[None]*q for _ in range(n)]
    for (i,j), t in times.items():
        for v, sign in ((i, t%2 == 0), (j, t%2 != 0)):
            assert signed[v][t] is None or signed[v][t] == sign
            signed[v][t] = sign
    allowed = []
    for row in signed:
        for c in range(q):
            assert row[c] is None or row[(c+1)%q] is None or row[c] != row[(c+1)%q]
        words = set()
        for w in range(2**len(pairs)):
            if all((row[a] is None or row[a] == (w>>j&1 == 0)) and
                   (row[b] is None or row[b] == (w>>j&1 == 1))
                   for j,(a,b) in enumerate(pairs)):
                words.add(w)
        assert words
        allowed.append(words)
    assert all(not allowed[i].intersection(allowed[j])
               for (i,j),t in times.items() if t not in core)
    return allowed, pairs, times


def main():
    evidence = json.loads((ROOT/'verification/sparse-capacity-allocation-20261202/certificates.json').read_text())
    positive = evidence['positive']
    clock = json.loads((ROOT/positive['source']).read_text())
    allowed, pairs, times = options(clock, positive['core'])
    assignment = positive['assignment']
    assert len(assignment) == clock['size'] and positive['capacity'] == 5
    assert all(w in allowed[v] for v,w in enumerate(assignment))
    assert all(assignment.count(w) <= 5 for w in range(2**len(pairs)))
    clique = next(r['clique'] for r in clock['negative'] if r['core'] == positive['core'])
    assert len(set(clique)) == 6
    assert all(times[min(i,j),max(i,j)] in positive['core'] for i,j in combinations(clique,2))

    negative = evidence['nonface_hall']
    allowed, pairs, _ = options(negative, negative['core'])
    assert len(pairs) == 2
    wires, words = negative['hall']['wires'], set(negative['hall']['words'])
    assert len(wires) == len(set(wires)) == 16
    assert all(0 <= v < negative['size'] for v in wires)
    assert set().union(*(allowed[v] for v in wires)) == words == {1,2,3}
    assert len(wires) > 5*len(words)
    face_checks = []
    for face in product((None,0,1), repeat=len(pairs)):
        cells = {w for w in range(2**len(pairs))
                 if all(b is None or (w>>j&1) == b for j,b in enumerate(face))}
        forced = [v for v, choices in enumerate(allowed) if choices <= cells]
        assert len(forced) <= 5*len(cells)
        face_checks.append(dict(face=face, cells=sorted(cells), forced_count=len(forced)))
    print(json.dumps(dict(status='PASS', positive_wires=clock['size'],
                         positive_core=positive['core'], core_six_clique=clique,
                         hall_wires=len(wires), hall_words=len(words),
                         all_cube_faces=face_checks)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must remain enabled')
    main()

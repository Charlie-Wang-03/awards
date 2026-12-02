"""Independent standard-library rational check of the C15 cover and LP dual."""
import json
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
Q = 15
FULL = (1 << Q)-1


def triple(a,b,c):
    return (a != b and c != b) if b != -1 else a != -1 and c != -1 and a != c


def catalog():
    result = set()
    def visit(prefix):
        if len(prefix) == Q:
            if not triple(prefix[-2],prefix[-1],prefix[0]): return
            if not triple(prefix[-1],prefix[0],prefix[1]): return
            result.add((sum(1 << i for i,b in enumerate(prefix) if b == 1),
                        sum(1 << i for i,b in enumerate(prefix) if b == 0)))
            return
        for b in (-1,0,1):
            if len(prefix) < 2 or triple(prefix[-2],prefix[-1],b):
                visit(prefix+(b,))
    visit(())
    return result


def rotate(v,h):
    return ((v << h) | (v >> (Q-h))) & FULL


def orbit(v):
    return {rotate(w,h) for w in (v,FULL^v) for h in range(Q)}


def check():
    data = json.loads((ROOT/'verification/fifteen-phase-cover-20261202/cover.json').read_text())
    rows = catalog()
    assert len(rows) == 1366
    assert Counter((p|n).bit_count() for p,n in rows) == {8:30,10:756,12:550,14:30}
    weights = {}
    for entry in data['weights']:
        group = orbit(entry['representative'])
        assert len(group) == entry['size']
        weight = Fraction(entry['weight'])
        assert weight > 0
        for w in group:
            assert w not in weights
            weights[w] = weight
    assert len(weights) == 690
    totals, groups = Counter(), {}
    for p,n in rows:
        matches = [w for w in weights if w&p == p and not w&n]
        assert sum(weights[w] for w in matches) == 1
        length = (p|n).bit_count()
        for w in matches:
            assert groups.get(w,length) == length
            groups[w] = length
    for w,weight in weights.items():
        totals[groups[w]] += weight
    assert dict(totals) == {8:Fraction(15,4),10:Fraction(63),12:Fraction(175,2),14:Fraction(15)}
    assert sum(weights.values()) == Fraction(677,4)
    assert sum(int(v) for v in totals.values()) == 168

    # The dual witnesses that averaging arbitrary covers over the symmetry
    # group cannot improve the *fractional* cover value. It is not used to
    # assert an exact separated-family or coherent-family capacity.
    remaining, word_orbits = set(range(1 << Q)), []
    while remaining:
        group = orbit(min(remaining))
        word_orbits.append(group)
        remaining -= group
    dual = [(tuple(entry['row']),Fraction(entry['weight'])) for entry in data['dual']]
    assert all(row in rows and weight >= 0 for row,weight in dual)
    assert sum(weight for _,weight in dual) == Fraction(677,4)
    for group in word_orbits:
        load = sum(sum(w&p == p and not w&n for w in group)*weight
                   for (p,n),weight in dual)
        assert load <= len(group)
    print('PASS: 1366 maximal rows; 690 weighted words; all row weights exactly 1; '
          'group bounds 3+63+87+15=168; exact fractional cover optimum 677/4.')


if __name__ == '__main__':
    if not __debug__: raise RuntimeError('Do not disable assertions.')
    check()

"""Exact standard-library check of a fixed-phase, non-K5 collapse obstruction.

This does not certify the conjectured existence of a successful phase in
arbitrary schedules. No SAT solver or external package is used.
"""
import json
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EVIDENCE = ROOT / 'verification' / 'collapse-locality-20261110'


def check(data):
    n, q = data['n'], data['q']
    pairs = list(combinations(range(n), 2))
    times = dict(zip(pairs, data['values'], strict=True))
    assert q >= 7 and all(0 <= t < q for t in times.values())
    triples = list(combinations(range(n), 3))
    for i, j, k in triples:
        a, b, c = (times[p] for p in ((i, j), (i, k), (j, k)))
        assert min(a, c) <= b <= max(a, c)
        assert abs(a-c) >= 2
        assert abs(a-b) <= q-2 and abs(b-c) <= q-2

    order = list(range(n))
    pending = set(pairs)
    events = []
    while pending:
        time = min(times[p] for p in pending)
        ready = next((p for p in sorted(pending) if times[p] == time and
                      abs(order.index(p[0])-order.index(p[1])) == 1), None)
        assert ready is not None, (time, order, pending)
        i, j = map(order.index, ready)
        order[i], order[j] = order[j], order[i]
        events.append([time, *ready])
        pending.remove(ready)
    assert order == list(reversed(range(n)))
    for v in range(n):
        incident = [(t, v == i) for t, i, j in events if v in (i, j)]
        for (a, sa), (b, sb) in zip(incident, incident[1:]):
            assert sa == sb or b-a >= 2
        first, last = incident[0], incident[-1]
        assert first[1] != last[1] or first[0]+q-last[0] >= 2

    phases = []
    for phase in range(q):
        def cut_order(start):
            return sorted(range(n), key=lambda v: sum(
                ((u < v) == ((times[min(u, v), max(u, v)]-start)//q % 2 == 0))
                for u in range(n) if u != v))

        order = cut_order(phase)
        transformed = {p: max(0, (t-phase) % q-2) for p, t in times.items()}
        bad = set()
        for i, j, k in combinations(order, 3):
            a, b, c = (transformed[tuple(sorted(p))]
                       for p in ((i, j), (i, k), (j, k)))
            assert min(a, c) <= b <= max(a, c)
            if abs(a-c) < 2 or abs(a-b) > q-4 or abs(b-c) > q-4:
                bad.add(tuple(sorted((i, j, k))))

        # Check the five-phase description independently of the collapse test.
        local = {p: (t-phase+1) % q for p, t in times.items()}
        localized = set()
        for i, j, k in combinations(cut_order(phase-1), 3):
            a, b, c = (local[tuple(sorted(p))] for p in ((i, j), (i, k), (j, k)))
            assert min(a, c) <= b <= max(a, c)
            if max(a, b, c) <= 4 and abs(a-c) < 4:
                localized.add(tuple(sorted((i, j, k))))
        assert bad == localized

        masks = [sum(1 << v for v in tri) for tri in bad]
        colours = [c for c in range(0, 1 << n, 2)
                   if all(c & mask not in (0, mask) for mask in masks)]
        k5s = [vertices for vertices in combinations(range(n), 5)
               if all(tri in bad for tri in combinations(vertices, 3))]
        phases.append(dict(phase=phase, bad_triples=sorted(bad),
                           colourings_mod_complement=len(colours),
                           first_colouring=colours[0] if colours else None,
                           complete_bad_five_sets=k5s))
    assert phases[0]['colourings_mod_complement'] == 0
    assert phases[0]['complete_bad_five_sets'] == []
    assert any(p['colourings_mod_complement'] for p in phases[1:])
    return dict(n=n, q=q, adjacent_reversal=events, phases=phases,
                status='PASS', scope='fixed-phase obstruction only')


def main():
    if not __debug__:
        raise RuntimeError('Assertions must remain enabled for the exact checker')
    data = json.loads((EVIDENCE / 'nonclique-witness.json').read_text(encoding='utf-8'))
    result = check(data)
    output = EVIDENCE / 'exact-check.json'
    output.write_text(json.dumps(result, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(dict(status=result['status'], n=result['n'], q=result['q'],
                         phase_colourings=[p['colourings_mod_complement']
                                           for p in result['phases']])))


if __name__ == '__main__':
    main()

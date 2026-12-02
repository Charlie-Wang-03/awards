"""Row-constrained exact insertion reachability; exploratory profile falsification.

Bitsets transport all candidate maximal rows simultaneously through the existing
insertion automaton. Every returned clock and every row event is rechecked.
No uniformity of random path sampling or universal extremal claim is asserted.
"""
import argparse
import json
import random
import time
from itertools import combinations, product
from math import comb
from pathlib import Path
from check_single_wire_extension import InsertionDP, extended_clock, valid_clock

def fixed_hole_rows(q, h):
    """All maximal partial proper binary rows with h independent cyclic holes."""
    assert q >= 3 and q % 2 == 1 and 1 <= h <= q//2 and h % 2 == 1
    masks = []
    for compressed in combinations(range(q-h+1),h):
        hole_positions = [v+i for i,v in enumerate(compressed)]
        if hole_positions[0] == 0 and hole_positions[-1] == q-1:
            continue
        masks.append(sum(1 << i for i in hole_positions))
    result = []
    for holes in sorted(masks):
        occupied = [i for i in range(q) if not holes >> i & 1]
        p = sum(1 << v for j,v in enumerate(occupied) if j % 2 == 0)
        m = ((1 << q)-1) ^ holes ^ p
        result.extend(((p,m),(m,p)))
    return result



def check_rows(q, times, codes, rows):
    assert len(set(codes)) == len(codes)
    assert valid_clock(len(codes), q, times)
    for (i, j), t in times.items():
        u, v = (i, j) if t % 2 == 0 else (j, i)
        assert rows[codes[u]][0] >> t & 1
        assert rows[codes[v]][1] >> t & 1


class RowInsertion:
    def __init__(self, q, times, codes, rows):
        self.q, self.codes, self.rows = q, codes, rows
        self.dp = InsertionDP(len(codes), q, times)
        self.initial = (1 << len(rows))-1
        for c in codes:
            self.initial &= ~(1 << c)
        self.transitions = []
        for t in range(q):
            masks = {0: self.initial}
            old = {}
            for movement in (-1, 1):
                positive = (movement == 1) == (t % 2 == 0)
                side = 0 if positive else 1
                masks[movement] = sum(1 << c for c, r in enumerate(rows) if r[side] >> t & 1)
                old[movement] = sum(1 << v for v, c in enumerate(codes)
                                    if rows[c][1-side] >> t & 1)
            self.transitions.append([
                [(s, d, crossed, masks[d]) for s, d, crossed in outgoing
                 if not d or not crossed & ~old[d]]
                for outgoing in self.dp.transitions[t]])

    def solve(self, position, rng, recover=True):
        n, q = self.dp.n, self.q
        left = (1 << position)-1
        right = ((1 << n)-1) ^ left
        start = (position, 0, 0)
        layer = {start: self.initial}
        parents = []
        for t in range(q):
            following, links = {}, {}
            for state, candidates in layer.items():
                r, previous, first = state
                for s, movement, crossed, mask in self.transitions[t][r]:
                    if previous and movement and previous != movement:
                        continue
                    if movement and crossed & ~(right if movement == 1 else left):
                        continue
                    keep = candidates & mask
                    if not keep:
                        continue
                    key = (s, movement, movement if t == 0 else first)
                    following[key] = following.get(key, 0) | keep
                    if recover:
                        links.setdefault(key, []).append((state, crossed, keep))
            layer = following
            parents.append(links)
        ends = {s: mask for s, mask in layer.items() if s[0] == n-position and
                not (s[1] and s[2] and s[1] == s[2])}
        available = 0
        for mask in ends.values():
            available |= mask
        if not available or not recover:
            return available, None
        code = rng.choice([c for c in range(len(self.rows)) if available >> c & 1])
        state = rng.choice([s for s, mask in ends.items() if mask >> code & 1])
        values = [None]*n
        for t in range(q-1, -1, -1):
            prior, crossed, _ = rng.choice([p for p in parents[t][state] if p[2] >> code & 1])
            for v in range(n):
                if crossed >> v & 1:
                    assert values[v] is None
                    values[v] = t
            state = prior
        assert all(t is not None for t in values)
        clock = extended_clock(n, q, self.dp.times, position, values)
        new_codes = self.codes[:]
        new_codes.insert(position, code)
        check_rows(q, clock, new_codes, self.rows)
        return available, (clock, new_codes)


def sharp_group(q, h, rows):
    levels = [list(range(3,q-1,2)), list(range(2,q-2,2)), list(range(3,q-3,2))]
    vertices = [(a, x) for a, lev in enumerate(levels) for x in range(1 << len(lev))]
    times = {}
    pos, neg = [0]*len(vertices), [0]*len(vertices)
    for i, j in combinations(range(len(vertices)), 2):
        a, x = vertices[i]
        b, y = vertices[j]
        t = {(0,1):0, (0,2):1, (1,2):q-1}[a,b] if a != b else levels[a][len(levels[a])-(x^y).bit_length()]
        times[i,j] = t
        u, v = (i,j) if t % 2 == 0 else (j,i)
        pos[u] |= 1 << t
        neg[v] |= 1 << t
    selected, codes = [], []
    for v, (p, m) in enumerate(zip(pos, neg)):
        choices = [c for c, (a,b) in enumerate(rows) if a & p == p and b & m == m]
        if choices:
            selected.append(v)
            codes.append(choices[0])
    clock = {(i,j): times[selected[i], selected[j]] for i,j in combinations(range(len(codes)),2)}
    check_rows(q, clock, codes, rows)
    n = (q-1)//2
    assert len(codes) == 2*comb(n,h)+comb(n-1,h-1)
    return clock, codes


def brute_regression():
    q = 5
    rows = fixed_hole_rows(q,1)
    rng = random.Random(0)
    tested = 0
    for codes in combinations(range(len(rows)), 2):
        for t in range(q):
            old = {(0,1):t}
            side = t % 2
            if not (rows[codes[0]][side] >> t & 1 and rows[codes[1]][1-side] >> t & 1):
                continue
            model = RowInsertion(q, old, list(codes), rows)
            for slot in range(3):
                expected = 0
                for values in product(range(q), repeat=2):
                    order = [0,1]
                    order.insert(slot,2)
                    clock = {(i,j): values[v if u == 2 else u] if 2 in (u,v) else t
                             for i,j in combinations(range(3),2) for u,v in [(order[i],order[j])]}
                    if not valid_clock(3,q,clock):
                        continue
                    for c, row in enumerate(rows):
                        new_codes = list(codes)
                        new_codes.insert(slot,c)
                        if all(rows[new_codes[i]][phase%2] >> phase & 1 and
                               rows[new_codes[j]][1-phase%2] >> phase & 1
                               for (i,j),phase in clock.items()):
                            expected |= 1 << c
                actual, _ = model.solve(slot,rng)
                assert actual == expected, (codes,t,slot,actual,expected)
                tested += 1
    return tested


def verify_retained():
    root = Path(__file__).resolve().parents[1]
    reports = []
    for q,h in ((13,3),(15,3),(15,5)):
        path = root/'verification/hole-profile-insertion-20261202'/f'q{q}-h{h}.json'
        data = json.loads(path.read_text())
        rows = fixed_hole_rows(q,h)
        assert [list(r) for r in rows] == data['rows']
        # Check the local maximality predicate directly, independently of
        # independent-hole enumeration and event consistency.
        for p,m in rows:
            row = [1 if p >> t & 1 else 0 if m >> t & 1 else -1 for t in range(q)]
            assert row.count(-1) == h
            for t in range(q):
                a,b,c = row[(t-1)%q],row[t],row[(t+1)%q]
                assert (a != b and c != b) if b != -1 else (a != -1 and c != -1 and a != c)
        n = data['size']
        clock = dict(zip(combinations(range(n),2),data['times']))
        assert len(clock) == n*(n-1)//2
        check_rows(q,clock,data['codes'],rows)
        original,codes = sharp_group(q,h,rows)
        model = RowInsertion(q,original,codes,rows)
        counts = [model.solve(slot,random.Random(0),recover=False)[0].bit_count()
                  for slot in range(len(codes)+1)]
        assert counts == data['initial_extension_row_counts'] == [0]*(len(codes)+1)
        reports.append(dict(period=q,holes=h,verified_clock_size=n,
                            sharp_fixed_row_extension_slots=len(counts)))
    return reports


def run(q, h, seconds, seed):
    rows = fixed_hole_rows(q,h)
    current, codes = sharp_group(q,h,rows)
    target = len(codes)+1
    rng = random.Random(seed)
    start = time.monotonic()
    seen, rounds, dead, initial_slots = set(), 0, 0, []
    model = RowInsertion(q,current,codes,rows)
    for slot in range(len(codes)+1):
        possible, example = model.solve(slot,rng)
        initial_slots.append(possible.bit_count())
        if example is not None:
            current,codes = example
            break
    while len(codes)<target and time.monotonic()-start<seconds:
        n = len(codes)
        removed = set(rng.sample(range(n),rng.choice([1,2,3])))
        kept = [i for i in range(n) if i not in removed]
        trial = {(i,j):current[kept[i],kept[j]] for i,j in combinations(range(len(kept)),2)}
        trial_codes = [codes[i] for i in kept]
        while len(trial_codes)<target:
            model = RowInsertion(q,trial,trial_codes,rows)
            slots = list(range(len(trial_codes)+1))
            rng.shuffle(slots)
            example = None
            for slot in slots:
                _, example = model.solve(slot,rng)
                if example is not None:
                    break
            if example is None:
                break
            trial, trial_codes = example
        rounds += 1
        if len(trial_codes)>=n:
            current,codes = trial,trial_codes
            seen.add((tuple(codes),tuple(current.values())))
        else:
            dead += 1
        if rounds % 10 == 0:
            print(dict(rounds=rounds,distinct=len(seen),seconds=time.monotonic()-start),flush=True)
    out = dict(period=q,holes=h,target=target,size=len(codes),rounds=rounds,distinct=len(seen),
               dead=dead,initial_extension_row_counts=initial_slots,seconds=time.monotonic()-start,
               seed=seed,codes=codes,rows=rows,times=[current[p] for p in combinations(range(len(codes)),2)],
               status='candidate_profile_counterexample' if len(codes)>=target else 'bounded_search_no_counterexample',
               scope='Exact-clock stronger-profile falsification; not an original planar counterexample')
    Path(f'artifacts/hole-profile-insertion-{q}-{h}-20261202.json').write_text(json.dumps(out,indent=2)+'\n')
    print({k:v for k,v in out.items() if k not in ('codes','rows','times')},flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--q',type=int,default=15)
    p.add_argument('--h',type=int,default=3)
    p.add_argument('--seconds',type=int,default=120)
    p.add_argument('--seed',type=int,default=20261211)
    p.add_argument('--regression',action='store_true')
    p.add_argument('--verify-retained',action='store_true')
    a = p.parse_args()
    if a.verify_retained:
        print(json.dumps(verify_retained(),indent=2),flush=True)
    elif a.regression:
        print('brute regression cases',brute_regression(),flush=True)
    else:
        run(a.q,a.h,a.seconds,a.seed)

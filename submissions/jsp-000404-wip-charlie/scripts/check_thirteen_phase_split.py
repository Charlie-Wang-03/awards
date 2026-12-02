"""Independently check the C13 split-capacity finite certificates.

Standard library only. This verifies the CNF's mathematical premises as well as
its RUP proof. Lean correspondence and kernel checking remain separate tasks.
"""
import argparse
from functools import lru_cache
import hashlib
from itertools import combinations, permutations, product
import json
from pathlib import Path
from check_eleven_phase_capacity import check_lrat, require

Q = 13
FULL = (1 << Q) - 1


def catalog():
    rows = []
    for holes in range(1 << Q):
        if holes.bit_count() % 2 != 1:
            continue
        if any(holes >> i & 1 and holes >> ((i+1) % Q) & 1 for i in range(Q)):
            continue
        occupied = [i for i in range(Q) if not holes >> i & 1]
        p = sum(1 << i for j, i in enumerate(occupied) if j % 2 == 0)
        n = FULL ^ holes ^ p
        rows.extend(((p, n), (n, p)))
    return rows


ROWS = catalog()


def check_catalog():
    def triple(a, b, c):
        return (a != b and c != b) if b >= 0 else {a, c} == {0, 1}
    found = set()
    def visit(prefix):
        if len(prefix) == Q:
            if triple(prefix[-2], prefix[-1], prefix[0]) and triple(prefix[-1], prefix[0], prefix[1]):
                found.add((sum(1 << i for i, v in enumerate(prefix) if v == 1),
                           sum(1 << i for i, v in enumerate(prefix) if v == 0)))
            return
        for bit in (-1, 0, 1):
            if len(prefix) < 2 or triple(prefix[-2], prefix[-1], bit):
                visit((*prefix, bit))
    visit(())
    require(found == set(ROWS) and len(ROWS) == 520, 'Incomplete maximal-row catalog')


def shared(i, j):
    mask = (ROWS[i][0] & ROWS[j][1]) | (ROWS[i][1] & ROWS[j][0])
    return frozenset(t for t in range(Q) if mask >> t & 1)


@lru_cache(maxsize=200000)
def valid_tuples(tri):
    edges = tuple(combinations(tri, 2))
    result = []
    for values in product(*(shared(*e) for e in edges)):
        times = dict(zip(edges, values))
        before = {}
        for (a, b), t in times.items():
            before[a, b] = bool(ROWS[a][0] >> t & 1) == (t % 2 == 0)
            before[b, a] = not before[a, b]
        for a, b, c in permutations(tri):
            if before[a, b] and before[b, c] and before[a, c]:
                x, y, z = (times[tuple(sorted(e))] for e in ((a, b), (a, c), (b, c)))
                if min(x, z) <= y <= max(x, z):
                    result.append(values)
                break
    return tuple(result)


def core_incoherent(core):
    """Sound domain deletion; each accepted core ends in an empty triangle relation."""
    core = tuple(sorted(core))
    domains = {p: shared(*p) for p in combinations(core, 2)}
    if any(not d for d in domains.values()):
        return True
    while True:
        changed = False
        for tri in combinations(core, 3):
            edges = tuple(combinations(tri, 2))
            allowed = [v for v in valid_tuples(tri) if all(t in domains[p] for t, p in zip(v, edges))]
            if not allowed:
                return True
            for k, pair in enumerate(edges):
                mask = frozenset(v[k] for v in allowed)
                if mask != domains[pair]:
                    domains[pair] = mask
                    changed = True
        if not changed:
            return False


def cover():
    weights = {}
    for rep, weight in ((1171, 1), (1189, 2), (1331, 2), (1355, 2),
                        (1357, 2), (1363, 2), (1365, 2)):
        for word in (rep, FULL ^ rep):
            for shift in range(Q):
                value = ((word << shift) | (word >> (Q-shift))) & FULL
                require(value not in weights or weights[value] == weight, 'Conflicting weights')
                weights[value] = weight
    require(len(weights) == 182 and sum(weights.values()) == 338, 'Wrong weighted cover')
    for p, n in ROWS:
        require(sum(w for v, w in weights.items() if v & p == p and not v & n) == 4,
                'Wrong row weight')
    return weights


def check_case(stem, lengths, threshold, proof, replay):
    path = Path('artifacts') / (stem + '.cnf')
    lines = path.read_text(encoding='ascii').splitlines()
    header = lines[0].split()
    require(header[:2] == ['p', 'cnf'], 'Bad CNF header')
    nv, nc = map(int, header[2:])
    clauses = [list(map(int, line.split()[:-1])) for line in lines[1:]]
    require(len(clauses) == nc and all(line.split()[-1] == '0' for line in lines[1:]), 'Bad CNF body')
    require(all(c and all(0 < abs(v) <= nv for v in c) for c in clauses), 'CNF literal out of range')
    active = {i for i, (p, n) in enumerate(ROWS) if (p | n).bit_count() in lengths}
    weights = cover()
    group = {v: w for v, w in weights.items()
             if any(v & ROWS[i][0] == ROWS[i][0] and not v & ROWS[i][1] for i in active)}
    limit = sum(group.values()) - 4 * threshold
    require(limit >= 0, 'Invalid budget')
    expected = []
    nextvar = 521
    inputs = []
    for word, weight in sorted(group.items()):
        touching = [i+1 for i in sorted(active) if word & ROWS[i][0] == ROWS[i][0] and not word & ROWS[i][1]]
        expected.append([nextvar, *touching])
        inputs.extend([nextvar] * weight)
        nextvar += 1
    previous = None
    for lit in inputs:
        current = list(range(nextvar, nextvar+limit+1))
        nextvar += limit+1
        for j in range(limit+1):
            if previous is not None:
                expected.append([-previous[j], current[j]])
            if j == 0:
                expected.append([-lit, current[j]])
            elif previous is not None:
                expected.append([-lit, -previous[j-1], current[j]])
        previous = current
    expected.append([-previous[-1]])
    require(nextvar-1 == nv, 'Wrong counter variable count')
    structural = []
    core_histogram = {}
    for clause in clauses:
        if all(-520 <= lit <= -1 for lit in clause):
            core = tuple(sorted(-lit-1 for lit in clause))
            require(len(core) == len(set(core)) and set(core) <= active, 'Invalid core indices')
            require(core_incoherent(core), f'Unproved core {core}')
            core_histogram[len(core)] = core_histogram.get(len(core), 0)+1
        else:
            structural.append(clause)
    require(structural == expected, 'CNF differs from cover and sequential-counter model')
    result = dict(lengths=lengths, excluded_cardinality=threshold, maximal_rows=len(active),
                  group_weight=sum(group.values()), missing_budget=limit, clauses=nc,
                  verified_core_clauses=core_histogram, cnf_sha256=hashlib.sha256(path.read_bytes()).hexdigest())
    if replay:
        proofpath = Path('artifacts') / proof
        result['rup'] = check_lrat(proofpath, nv, clauses)
        result['lrat_sha256'] = hashlib.sha256(proofpath.read_bytes()).hexdigest()
    else:
        result['rup'] = 'explicitly skipped'
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--skip-rup', action='store_true')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    check_catalog()
    result = {'scope': 'Finite arithmetic and RUP replay; not a Lean or original-problem completion',
              'maximal_rows': len(ROWS), 'cases': []}
    for stem, lengths, threshold, proof in (
        ('thirteen-lengths-8-18-20261202', [8], 18, 'thirteen-lengths-8-18-trim-20261202.lrat'),
        ('thirteen-lengths-10-12-64-20261202-gac', [10, 12], 64,
         'thirteen-lengths-10-12-64-trim-20261202-gac.lrat')):
        checked = check_case(stem, lengths, threshold, proof, not args.skip_rup)
        result['cases'].append(checked)
        print(json.dumps(checked), flush=True)
    args.output.write_text(json.dumps(result, indent=2)+'\n')


if __name__ == '__main__':
    main()

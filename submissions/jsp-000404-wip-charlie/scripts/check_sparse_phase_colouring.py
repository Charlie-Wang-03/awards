"""Replay finite sparse-phase certificates without using the colouring search."""
import json
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def main():
    if not __debug__:
        raise RuntimeError('Assertions must remain enabled')
    bundle = json.loads((ROOT / 'verification/sparse-phase-colouring-20261202/positive-witnesses.json')
                        .read_text(encoding='utf-8'))
    for record in bundle['witnesses']:
        source = json.loads((ROOT / record['source']).read_text(encoding='utf-8'))
        n, q = source['size'], source['doubled_period']
        pairs = list(combinations(range(n), 2))
        assert len(source['times']) == len(pairs)
        times = dict(zip(pairs, source['times']))
        assert q >= 5 and q % 2 == 1
        assert all(type(t) is int and 0 <= t < q for t in times.values())
        for i, j, k in combinations(range(n), 3):
            a, b, c = times[i, j], times[i, k], times[j, k]
            assert min(a, c) <= b <= max(a, c)
            assert abs(a - c) >= 2
            assert abs(a - b) <= q - 2 and abs(b - c) <= q - 2
        cert = record['certificate']
        core, matching = cert['core'], cert['matching']
        colours, bits = cert['colours'], cert['bits']
        assert len(core) == 5 and core == sorted(set(core))
        assert all((core[(i + 1) % 5] - core[i]) % q % 2 == 1 for i in range(5))
        assert sorted(core + [v for pair in matching for v in pair]) == list(range(q))
        assert all(len(pair) == 2 and (pair[1] - pair[0]) % q == 1 for pair in matching)
        assert len(colours) == len(bits) == n
        assert all(type(c) is int and 0 <= c < 5 for c in colours)
        assert all(len(row) == len(matching) and all(type(b) is int and b in (0, 1) for b in row)
                   for row in bits)
        for (i, j), phase in times.items():
            if phase in core:
                assert colours[i] != colours[j]
                continue
            index = next(k for k, pair in enumerate(matching) if phase in pair)
            positive, negative = (i, j) if phase % 2 == 0 else (j, i)
            assert matching[index][bits[positive][index]] == phase
            assert matching[index][bits[negative][index]] != phase
        codes = [(c, *row) for c, row in zip(colours, bits)]
        assert len(set(codes)) == n == cert['code_count']
        capacity = 5 * 2 ** ((q - 5) // 2)
        assert n <= capacity == cert['capacity']
        print(f'PASS {record["label"]}: N={n}, q={q}, core={core}, '
              f'{n} distinct codes in a set of size {capacity}')
    cycle = bundle['induced_five_cycle']
    source = json.loads((ROOT / cycle['source']).read_text(encoding='utf-8'))
    times = dict(zip(combinations(range(source['size']), 2), source['times']))
    vertices, core = cycle['vertices'], cycle['core']
    assert len(set(vertices)) == 5
    edges = [list(pair) for pair in combinations(vertices, 2) if times[pair] in core]
    assert edges == cycle['edges'] and len(edges) == 5
    assert all(sum(v in pair for pair in edges) == 2 for v in vertices)
    # A simple two-regular graph on five vertices is necessarily the five-cycle.
    print('PASS induced five-cycle: the sparse core graph can be nonperfect')
    unique = json.loads((ROOT / 'verification/sparse-phase-colouring-20261202/unique-core-39.json')
                        .read_text(encoding='utf-8'))
    n, q = unique['size'], unique['doubled_period']
    times = dict(zip(combinations(range(n), 2), unique['times']))
    all_cores = {core for core in combinations(range(q), 5)
                 if all((core[(i + 1) % 5] - core[i]) % q % 2 == 1 for i in range(5))}
    good_core = tuple(unique['positive']['core'])
    excluded = set()
    for witness in unique['negative']:
        core, clique = tuple(witness['core']), witness['clique']
        assert core in all_cores and core not in excluded
        assert len(set(clique)) == 6 and all(0 <= v < n for v in clique)
        assert all(times[tuple(sorted(pair))] in core for pair in combinations(clique, 2))
        excluded.add(core)
    assert good_core in all_cores and good_core not in excluded
    assert excluded | {good_core} == all_cores and len(all_cores) == 77
    print('PASS unique core on 39 wires: 76 explicit six-cliques and one checked five-colouring')
    print('Finite certificates only; universal sparse-core selection remains unproved.')


if __name__ == '__main__':
    main()

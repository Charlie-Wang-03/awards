"""Find fixed-pair witnesses for every retained C13 core of size at most five.

Discovery is not trusted: emitted Lean statements check each witness by kernel
reduction. The JSON also maps the exact retained CNF clause IDs to witnesses.
"""
import argparse
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
from check_thirteen_phase_split import shared, valid_tuples


@lru_cache(maxsize=200000)
def projected(a, b, c):
    tri = tuple(sorted((a, b, c)))
    position = list(combinations(tri, 2)).index((a, b))
    return frozenset(values[position] for values in valid_tuples(tri))


def witness(rows):
    for a, b in combinations(rows, 2):
        remaining = set(shared(a, b))
        for c in rows:
            if c != a and c != b:
                remaining.intersection_update(projected(a, b, c))
        if not remaining:
            return {'rows': rows, 'left': a, 'right': b}
    raise ValueError(f'No projected-pair witness for {rows}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--offset', type=int, default=0)
    parser.add_argument('--count', type=int, default=128)
    parser.add_argument('--all', action='store_true', help='Emit every 128-certificate batch and aggregate')
    args = parser.parse_args()
    if args.offset < 0 or args.count < 1:
        raise ValueError('Invalid batch bounds')
    six = json.loads(Path('artifacts/thirteen-six-row-gac-certificates-20261202.json').read_text())
    six_indices = {tuple(record['core']): i for i, record in enumerate(six)}
    certificates, index, cases = [], {}, {}
    for stem in ('thirteen-eight-reduced-20261202', 'thirteen-ten-twelve-reduced-20261202'):
        mapping = []
        for clause_id, line in enumerate(Path('artifacts', stem+'.cnf').read_text().splitlines()[1:], 1):
            data = list(map(int, line.split()))
            assert data[-1] == 0
            literals = data[:-1]
            if not literals or not all(-520 <= value <= -1 for value in literals):
                continue
            rows = tuple(sorted(-value-1 for value in literals))
            if len(rows) == 6:
                mapping.append({'clause': clause_id, 'kind': 'six', 'index': six_indices[rows]})
            elif 2 <= len(rows) <= 5:
                if rows not in index:
                    index[rows] = len(certificates)
                    certificates.append(witness(rows))
                mapping.append({'clause': clause_id, 'kind': 'projected', 'index': index[rows]})
            else:
                raise ValueError(f'Unsupported core size: {rows}')
        cases[stem] = mapping
    payload = {'scope': 'Witness discovery; Lean verifies emitted batches separately',
               'certificates': certificates, 'cases': cases}
    Path('artifacts/thirteen-projected-certificates-20261202.json').write_text(
        json.dumps(payload, separators=(',', ':'))+'\n', encoding='utf-8')
    offsets = range(0, len(certificates), 128) if args.all else [args.offset]
    batch_names = []
    for offset in offsets:
        count = 128 if args.all else args.count
        chosen = certificates[offset:offset+count]
        name = f'batch_{offset}'
        batch_names.append((offset, name))
        text = '''import JSP000404Research.ThirteenPhaseProjectedCore

/-! A finite batch of fixed-pair obstruction witnesses, checked in the kernel. -/

namespace JSP000404Research.ThirteenPhase.Projected

set_option maxRecDepth 131072
set_option maxHeartbeats 0

'''
        text += f'def {name} : List Certificate := [\n'
        text += ',\n'.join('  ⟨['+', '.join(map(str, cert['rows']))+f"], {cert['left']}, {cert['right']}⟩"
                       for cert in chosen) + ']\n\n'
        text += f'theorem {name}_valid : ∀ certificate ∈ {name}, certificate.Valid := by\n  decide +kernel\n\n'
        text += f'#print axioms {name}_valid\n\nend JSP000404Research.ThirteenPhase.Projected\n'
        output = Path(f'JSP000404Research/ThirteenPhaseProjectedBatch{offset}.lean')
        if not output.exists() or output.read_text(encoding='utf-8') != text:
            output.write_text(text, encoding='utf-8', newline='\n')
    if args.all:
        text = ''.join(f'import JSP000404Research.ThirteenPhaseProjectedBatch{offset}\n'
                       for offset, _ in batch_names)
        text += '\nnamespace JSP000404Research.ThirteenPhase.Projected\n\nset_option maxRecDepth 16384\nset_option maxHeartbeats 0\n\n'
        text += 'def allCertificates : List Certificate :=\n  '
        text += ' ++\n  '.join(name for _, name in batch_names) + '\n\n'
        text += 'theorem allCertificates_valid : ∀ certificate ∈ allCertificates, certificate.Valid := by\n'
        text += '  intro certificate hc\n  simp only [allCertificates, List.mem_append, or_assoc] at hc\n'
        text += '  rcases hc with ' + ' | '.join(f'h{i}' for i in range(len(batch_names))) + '\n'
        text += ''.join(f'  · exact {name}_valid certificate h{i}\n'
                        for i, (_, name) in enumerate(batch_names))
        text += '\ndef certificateBatches : List (List Certificate) := [\n  '
        text += ',\n  '.join(name for _, name in batch_names) + ']\n\n'
        text += 'theorem certificateBatches_valid : ∀ batch ∈ certificateBatches, ∀ c ∈ batch, c.Valid := by\n'
        text += '  intro batch hb\n  simp only [certificateBatches, List.mem_cons, List.not_mem_nil, or_false] at hb\n'
        text += '  rcases hb with ' + ' | '.join(f'h{i}' for i in range(len(batch_names))) + '\n'
        text += ''.join(f'  · subst batch; exact {name}_valid\n' for _, name in batch_names)
        text += '\n#print axioms allCertificates_valid\n\nend JSP000404Research.ThirteenPhase.Projected\n'
        Path('JSP000404Research/ThirteenPhaseProjectedCertificates.lean').write_text(text, encoding='utf-8', newline='\n')
    print(json.dumps({'projected_certificates': len(certificates),
                      'core_clauses_by_case': {k: len(v) for k, v in cases.items()},
                      'batches': len(batch_names), 'last_source': str(output)}))


if __name__ == '__main__':
    main()

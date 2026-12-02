"""Retain only initial CNF clauses used by an addition-only trimmed RUP proof.

This is a certificate transformation, not a proof checker. Recheck its output.
The initial-ID map records the exact subset needed for semantic transport.
"""
import argparse
import json
from pathlib import Path


def reduce(cnf, lrat, prefix):
    lines = cnf.read_text(encoding='ascii').splitlines()
    header = lines[0].split()
    if header[:2] != ['p', 'cnf']:
        raise ValueError('Bad DIMACS header')
    nv, nc = map(int, header[2:])
    initial = [list(map(int, line.split())) for line in lines[1:]]
    if len(initial) != nc or any(not c or c[-1] != 0 or 0 in c[:-1] for c in initial):
        raise ValueError('Malformed initial clauses')
    steps, used = [], set()
    for line in lrat.read_text(encoding='ascii').splitlines():
        data = list(map(int, line.split()))
        split = data.index(0, 1)
        sid, clause, hints = data[0], data[1:split], data[split+1:-1]
        if sid <= nc or data[-1] != 0 or any(h <= 0 or h >= sid for h in hints):
            raise ValueError('Only forward addition-only RUP traces are supported')
        used.update(h for h in hints if h <= nc)
        steps.append((sid, clause, hints))
    ids = sorted(used)
    mapping = {old: i+1 for i, old in enumerate(ids)}
    converted = []
    for k, (sid, clause, hints) in enumerate(steps):
        if sid in mapping:
            raise ValueError('Repeated clause ID')
        new_id = len(ids)+k+1
        new_hints = [mapping[h] for h in hints]
        mapping[sid] = new_id
        converted.append(' '.join(map(str, [new_id, *clause, 0, *new_hints, 0]))+'\n')
    Path(str(prefix)+'.cnf').write_text(
        f'p cnf {nv} {len(ids)}\n' + ''.join(
            ' '.join(map(str, initial[i-1]))+'\n' for i in ids), encoding='ascii')
    Path(str(prefix)+'.lrat').write_text(''.join(converted), encoding='ascii')
    Path(str(prefix)+'-initial-map.json').write_text(json.dumps(
        {'original_clauses': nc, 'retained_original_ids': ids}, indent=2)+'\n', encoding='ascii')
    print({'original_clauses': nc, 'retained': len(ids), 'proof_steps': len(steps)})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cnf', type=Path)
    parser.add_argument('lrat', type=Path)
    parser.add_argument('output_prefix', type=Path)
    args = parser.parse_args()
    reduce(args.cnf, args.lrat, args.output_prefix)


if __name__ == '__main__':
    main()

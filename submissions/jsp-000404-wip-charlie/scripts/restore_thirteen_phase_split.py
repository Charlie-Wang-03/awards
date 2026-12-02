"""Restore the five preserved C13 proof inputs into the ignored artifacts folder."""
import gzip
import hashlib
import json
from pathlib import Path

PROJECT = Path(__file__).resolve().parents[1]
BUNDLE = PROJECT / 'verification' / 'thirteen-phase-split-wip-20261202'
EXPECTED = {
    'thirteen-lengths-8-18-20261202.cnf',
    'thirteen-lengths-8-18-trim-20261202.lrat',
    'thirteen-lengths-10-12-64-20261202-gac.cnf',
    'thirteen-lengths-10-12-64-trim-20261202-gac.lrat',
    'thirteen-six-row-gac-certificates-20261202.json',
}


def main():
    manifest = json.loads((BUNDLE / 'manifest.json').read_text(encoding='utf-8'))
    entries = manifest['files']
    if len(entries) != len(EXPECTED) or {e['artifact'] for e in entries} != EXPECTED:
        raise ValueError('Unexpected artifact names')
    restored = []
    for entry in entries:
        name = entry['artifact']
        if entry['compressed_file'] != name + '.gz':
            raise ValueError('Unexpected compressed filename')
        data = gzip.decompress((BUNDLE / (name + '.gz')).read_bytes())
        if len(data) != entry['bytes'] or hashlib.sha256(data).hexdigest() != entry['sha256']:
            raise ValueError(f'Invalid preserved input: {name}')
        target = PROJECT / 'artifacts' / name
        if target.exists() and target.read_bytes() != data:
            raise ValueError(f'Refusing to replace a different local file: {target}')
        restored.append((target, data))
    # Validate the complete set before creating any files.
    (PROJECT / 'artifacts').mkdir(exist_ok=True)
    for target, data in restored:
        if not target.exists():
            target.write_bytes(data)
        print(f'Verified {target.name} ({len(data)} bytes)')


if __name__ == '__main__':
    main()

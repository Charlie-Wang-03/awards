"""Hash-check and restore the retained C15 three-hole propositional certificate."""
import gzip
import argparse
import hashlib
import json
from pathlib import Path
from reduce_initial_lrat import reduce

ROOT=Path(__file__).resolve().parents[1]


def main(output_dir=None):
    folder=ROOT/'verification/fifteen-three-hole-20261202'
    manifest=json.loads((folder/'manifest.json').read_text())
    for name,entry in manifest.items():
        packed=(folder/name).read_bytes()
        assert hashlib.sha256(packed).hexdigest()==entry['sha256']
        raw=gzip.decompress(packed)
        assert hashlib.sha256(raw).hexdigest()==entry['uncompressed_sha256']
        if name=='capacity.cnf.gz':cnf=raw
        elif name=='capacity.lrat.gz':lrat=raw
    artifacts=ROOT/'artifacts' if output_dir is None else Path(output_dir).resolve()
    artifacts.mkdir(parents=True,exist_ok=True)
    cnf_path=artifacts/'fifteen-three-hole-certified.cnf'
    lrat_path=artifacts/'fifteen-three-hole-certified.lrat'
    cnf_path.write_bytes(cnf);lrat_path.write_bytes(lrat)
    reduce(cnf_path,lrat_path,artifacts/'pair-phase-capacity-reduced-20261202')


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must remain enabled')
    parser=argparse.ArgumentParser();parser.add_argument('--output-dir',type=Path)
    main(parser.parse_args().output_dir)

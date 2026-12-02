"""Describe every retained C13 clause by a proved semantic constructor.

This is untrusted generation. The emitted formula-equality theorems require
the Lean kernel to compare the interpretation with the exact LRAT formula.
"""
import json
from pathlib import Path
from check_thirteen_phase_split import ROWS, cover


def structural(lengths, threshold):
    active = [i for i, (p, n) in enumerate(ROWS) if (p | n).bit_count() in lengths]
    group = [(v, w) for v, w in sorted(cover().items())
             if any(v & ROWS[i][0] == ROWS[i][0] and not v & ROWS[i][1] for i in active)]
    limit = sum(w for _, w in group) - 4 * threshold
    missing, inputs = {}, []
    for i, (word, weight) in enumerate(group):
        clause = (521+i, *(r+1 for r in active
                           if word & ROWS[r][0] == ROWS[r][0] and not word & ROWS[r][1]))
        missing[clause] = i
        inputs.extend([521+i] * weight)
    nextvar, previous, counter = 521+len(group), None, []
    for literal in inputs:
        current = list(range(nextvar, nextvar+limit+1))
        nextvar += limit+1
        for j in range(limit+1):
            if previous is not None:
                counter.append((-previous[j], current[j]))
            if j == 0:
                counter.append((-literal, current[j]))
            elif previous is not None:
                counter.append((-literal, -previous[j-1], current[j]))
        previous = current
    counter.append((-previous[-1],))
    return missing, {clause: i for i, clause in enumerate(counter)}, len(group)


def main():
    payload = json.loads(Path('artifacts/thirteen-projected-certificates-20261202.json').read_text())
    preamble = '''import JSP000404Research.ThirteenPhaseClauseReferences
import JSP000404Research.ThirteenPhaseCounterData
import JSP000404Research.ThirteenPhaseProjectedCertificates
import JSP000404Research.ThirteenPhaseCASERefutation

/-! Exact semantic interpretation of the retained initial CNFs; generated, kernel checked. -/

namespace JSP000404Research.ThirteenPhase

set_option maxRecDepth 262144
set_option maxHeartbeats 0
set_option Elab.async false

'''
    for name, stem, lengths, threshold, count, budget in (
        ('eight', 'thirteen-eight-reduced-20261202', [8], 18, 78, 6),
        ('other', 'thirteen-ten-twelve-reduced-20261202', [10, 12], 64, 260, 4)):
        text = preamble.replace('CASE', name.capitalize())
        missing, counter, slots = structural(lengths, threshold)
        cores = {c['clause']: c for c in payload['cases'][stem]}
        references = []
        for i, line in enumerate(Path('artifacts', stem+'.cnf').read_text().splitlines()[1:], 1):
            clause = tuple(map(int, line.split()[:-1]))
            if i in cores:
                record = cores[i]
                if record['kind'] == 'six':
                    references.append(f'.six {record["index"]}')
                else:
                    batch, index = divmod(record['index'], 128)
                    references.append(f'.projected {batch} {index}')
            elif clause in missing:
                references.append(f'.cover {missing[clause]}')
            elif clause in counter:
                references.append(f'.counter {counter[clause]}')
            else:
                raise ValueError(f'Unclassified clause {stem}:{i}: {clause}')
        active = 'eightRows' if name == 'eight' else '(Finset.univ \\ eightRows)'
        text += f'''def {name}Interpret : ClauseReference {slots} → Sat.Clause :=
  interpretReference (by decide : 0 < {count}) Projected.certificateBatches
    {active} {name}CounterSlots {name}CounterInput {budget}

'''
        leaves = 0
        def emit(start, stop):
            nonlocal text, leaves
            suffix=f'{start}_{stop}'
            refs=f'{name}Refs_{suffix}'; model=f'{name}Model_{suffix}'
            eq=f'{name}Eq_{suffix}'; mapped=f'{name}Map_{suffix}'
            node=f'ThirteenPhaseSAT.{name}_refutation.node_{suffix}'
            if stop-start <= 128:
                leaves += 1
                text += f'def {refs} : List (ClauseReference {slots}) := [\n  '
                text += ',\n  '.join(references[start:stop]) + ']\n\n'
                text += f'def {model} : Sat.Fmla := {refs}.map {name}Interpret\n\n'
                text += f'theorem {mapped} : {refs}.map {name}Interpret = {model} := rfl\n\n'
                text += f'theorem {eq} : {model} = {node} := by\n  rfl\n\n'
            else:
                mid=(start+stop)//2
                lr,lm,le,lmap=emit(start,mid)
                rr,rm,re,rmap=emit(mid,stop)
                text += f'def {refs} : List (ClauseReference {slots}) := {lr} ++ {rr}\n\n'
                text += f'def {model} : Sat.Fmla := {lm} ++ {rm}\n\n'
                text += f'''theorem {mapped} : {refs}.map {name}Interpret = {model} := by
  change ({lr} ++ {rr}).map {name}Interpret = {lm} ++ {rm}
  rw [List.map_append, {lmap}, {rmap}]

theorem {eq} : {model} = {node} := by
  change {lm} ++ {rm} =
    ThirteenPhaseSAT.{name}_refutation.node_{start}_{mid} ++
      ThirteenPhaseSAT.{name}_refutation.node_{mid}_{stop}
  exact congrArg₂ (fun (a b : Sat.Fmla) ↦ a ++ b) {le} {re}

'''
            return refs,model,eq,mapped
        refs,model,eq,mapped=emit(0,len(references))
        text += f'''def {name}InitialReferences : List (ClauseReference {slots}) := {refs}

def {name}ModelFormula : Sat.Fmla := {model}

theorem {name}InitialReferences_map :
    {name}InitialReferences.map {name}Interpret = {name}ModelFormula := {mapped}

theorem {name}ModelFormula_eq :
    {name}ModelFormula = ThirteenPhaseSAT.{name}_refutation.formula := {eq}

#print axioms {name}ModelFormula_eq

'''
        print(f'{name}: {len(references)} exact references, {leaves} formula-tree leaves for kernel checking')
        text += 'end JSP000404Research.ThirteenPhase\n'
        Path(f'JSP000404Research/ThirteenPhase{name.capitalize()}CNFModel.lean').write_text(
            text, encoding='utf-8', newline='\n')
    Path('JSP000404Research/ThirteenPhaseCNFModel.lean').write_text(
        'import JSP000404Research.ThirteenPhaseEightCNFModel\n'
        'import JSP000404Research.ThirteenPhaseOtherCNFModel\n', encoding='utf-8', newline='\n')


if __name__ == '__main__':
    main()

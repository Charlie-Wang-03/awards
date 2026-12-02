"""Translate the preserved six-row deletion traces into kernel-checkable Lean data."""
from itertools import combinations
import argparse
import json
from pathlib import Path


def vector(values, prefix='!['):
    lines, line = [], prefix
    for index, value in enumerate(map(str, values)):
        piece = (', ' if index else '') + value
        if len(line) + len(piece) > 96 or '\n' in value:
            if index:
                line += ','
            lines.append(line)
            line = '    ' + value
        else:
            line += piece
    lines.append(line + ']')
    return '\n'.join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    variants = parser.add_mutually_exclusive_group()
    variants.add_argument('--fast', action='store_true')
    variants.add_argument('--bounded', action='store_true')
    args = parser.parse_args()
    traces = json.loads(Path('artifacts/thirteen-six-row-gac-certificates-20261202.json')
                        .read_text(encoding='utf-8'))
    pairs = list(combinations(range(6), 2))
    triangles = list(combinations(range(6), 3))
    assert len(traces) == 52
    text = '''import JSP000404Research.ThirteenPhaseData
import JSP000404Research.ElevenPhaseOrder
import JSP000404Research.PhaseDomainPropagation

/-!
# Six-row C13 phase-propagation certificates

Finite data are generated from the preserved traces. Their validity is checked by
kernel reduction, then connected to the generic deletion invariant. These are local
row obstructions, not the full capacity theorem or a planar lower bound.
-/

namespace JSP000404Research.ThirteenPhase.GAC

open PhaseDomainPropagation

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def pairVertices : Fin 15 → Fin 2 → Fin 6 :=
'''
    text += '  '+vector(vector(p) for p in pairs)+'\n\n'
    text += 'def triangleVertices : Fin 20 → Fin 3 → Fin 6 :=\n  '
    text += vector(vector(t) for t in triangles)+'\n\n'
    text += 'def triangleEdges : Fin 20 → Fin 3 → Fin 15 :=\n  '
    text += vector(vector(pairs.index(p) for p in combinations(t, 2)) for t in triangles)+'\n\n'
    text += 'def code : Fin 52 → Fin 6 → Fin 520 :=\n  '
    text += vector(vector(t['core']) for t in traces)+'\n\n'
    steps, conflicts = [], []
    for record in traces:
        core = record['core']
        trail = []
        for event in record['trail']:
            local_triangle = tuple(core.index(v) for v in event['triangle'])
            triangle = triangles.index(local_triangle)
            pair = tuple(core.index(v) for v in event['pair'])
            coordinate = list(combinations(local_triangle, 2)).index(pair)
            trail += [f'⟨{triangle}, {coordinate}, {phase}⟩' for phase in event['removed']]
        steps.append(vector(trail, '['))
        conflicts.append(triangles.index(tuple(core.index(v) for v in record['conflict'])))
    text += 'def steps : Fin 52 → List (Step (Fin 20) (Fin 13)) :=\n  '
    text += vector(steps)+'\n\n'
    text += 'def conflict : Fin 52 → Fin 20 :=\n  '+vector(conflicts)+'\n\n'
    text += '''def initialDomain (i : Fin 52) (edge : Fin 15) : Finset (Fin 13) :=
  Finset.univ.filter fun phase ↦
    (((positiveMask (code i (pairVertices edge 0)) &&&
       negativeMask (code i (pairVertices edge 1))) |||
      (negativeMask (code i (pairVertices edge 0)) &&&
       positiveMask (code i (pairVertices edge 1)))).testBit phase.val) = true

def before (r : Fin 520) (phase : Fin 13) : Bool :=
  row r phase == some (decide ((phase.val : ℤ) % 2 = 0))

def triangleRelation (i : Fin 52) (triangle : Fin 20) (x : Fin 3 → Fin 13) : Prop :=
  ElevenPhase.OrderedPhases (x 0).val (x 1).val (x 2).val
    (before (code i (triangleVertices triangle 0)) (x 0))
    (before (code i (triangleVertices triangle 0)) (x 1))
    (before (code i (triangleVertices triangle 1)) (x 2))

instance (i : Fin 52) (triangle : Fin 20) (x : Fin 3 → Fin 13) :
    Decidable (triangleRelation i triangle x) :=
  inferInstanceAs (Decidable (ElevenPhase.OrderedPhases (x 0).val (x 1).val (x 2).val
    (before (code i (triangleVertices triangle 0)) (x 0))
    (before (code i (triangleVertices triangle 0)) (x 1))
    (before (code i (triangleVertices triangle 1)) (x 2))))

theorem valid_traces : ∀ i : Fin 52,
    ValidTrace triangleEdges (triangleRelation i) (initialDomain i) (steps i) := by
  decide +kernel

theorem empty_triangles : ∀ i : Fin 52, ¬∃ x,
    Compatible (run triangleEdges (initialDomain i) (steps i))
      (triangleEdges (conflict i)) (triangleRelation i (conflict i)) x := by
  decide +kernel

theorem core_impossible (i : Fin 52) (assignment : Fin 15 → Fin 13)
    (hdom : Realizes (initialDomain i) assignment)
    (hrel : ∀ triangle, triangleRelation i triangle
      (fun j ↦ assignment (triangleEdges triangle j))) : False :=
  false_of_trace triangleEdges (triangleRelation i) (initialDomain i) (steps i)
    (valid_traces i) (conflict i) (empty_triangles i) assignment hdom hrel

#print axioms core_impossible

end JSP000404Research.ThirteenPhase.GAC
'''
    suffix = 'Bounded' if args.bounded else ('Fast' if args.fast else '')
    if suffix:
        text = text.replace('import JSP000404Research.PhaseDomainPropagation',
                            f'import JSP000404Research.PhaseDomainPropagation{suffix}')
        text = text.replace('ThirteenPhase.GAC', f'ThirteenPhase.GAC{suffix}')
    Path(f'JSP000404Research/ThirteenPhasePropagation{suffix}.lean').write_text(
        text, encoding='utf-8', newline='\n')
    print('Generated 52 six-row traces; Lean kernel verification is still required')


if __name__ == '__main__':
    main()

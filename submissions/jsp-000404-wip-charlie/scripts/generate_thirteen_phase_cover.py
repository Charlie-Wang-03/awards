"""Generate the C13 split weighted-cover facts for kernel verification."""
from pathlib import Path
from generate_eleven_phase_data import catalog, orbit
from generate_thirteen_phase_propagation import vector


def main():
    rows = catalog(13)
    weights = {word: weight for rep, weight in
               ((1171, 1), (1189, 2), (1331, 2), (1355, 2), (1357, 2), (1363, 2), (1365, 2))
               for word in orbit(rep, 13)}
    slots = sorted(weights)
    eight_rows = [i for i, (p, n) in enumerate(rows) if (p | n).bit_count() == 8]
    eight_words = set(orbit(1171, 13)) | set(orbit(1331, 13))
    eight_slots = [i for i, word in enumerate(slots) if word in eight_words]
    text = '''import JSP000404Research.ThirteenPhaseData

/-! Exact C13 weighted-cover facts used in the two capacity refutations. -/

namespace JSP000404Research.ThirteenPhase

open scoped BigOperators

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def support (i : Fin 520) : Finset (Fin 182) :=
  Finset.univ.filter fun slot ↦ covers i slot = true

def eightRows : Finset (Fin 520) :=
'''
    text += '  ('+vector(eight_rows, '[')+').toFinset\n\n'
    text += 'def eightSlots : Finset (Fin 182) :=\n  '
    text += '('+vector(eight_slots, '[')+').toFinset\n\n'
    text += '''def otherSlots : Finset (Fin 182) := Finset.univ \\ eightSlots

theorem group_weights : (∑ s ∈ eightSlots, slotWeight s) = 78 ∧
    (∑ s ∈ otherSlots, slotWeight s) = 260 := by
  decide +kernel

theorem support_weight : ∀ i : Fin 520, (∑ s ∈ support i, slotWeight s) = 4 := by
  decide +kernel

theorem support_group : ∀ i : Fin 520,
    support i ⊆ if i ∈ eightRows then eightSlots else otherSlots := by
  decide +kernel

theorem missing_group_weight {group : Finset (Fin 182)} {selected : Finset (Fin 520)}
    (hgroup : ∀ i ∈ selected, support i ⊆ group)
    (hdisjoint : (↑selected : Set (Fin 520)).PairwiseDisjoint support) :
    (∑ s ∈ group \\ selected.biUnion support, slotWeight s) + 4 * selected.card =
      ∑ s ∈ group, slotWeight s := by
  have hsub : selected.biUnion support ⊆ group := by
    intro slot hslot
    obtain ⟨i, hi, hs⟩ := Finset.mem_biUnion.mp hslot
    exact hgroup i hi hs
  have hsum : (∑ s ∈ selected.biUnion support, slotWeight s) = 4 * selected.card := by
    rw [Finset.sum_biUnion hdisjoint]
    simp_rw [support_weight]
    simp [Nat.mul_comm]
  have h := Finset.sum_sdiff hsub (f := slotWeight)
  rw [hsum] at h
  exact h

#print axioms support_weight
#print axioms support_group
#print axioms missing_group_weight

end JSP000404Research.ThirteenPhase
'''
    Path('JSP000404Research/ThirteenPhaseCover.lean').write_text(
        text, encoding='utf-8', newline='\n')
    print('Generated split cover; kernel verification remains required')


if __name__ == '__main__':
    main()

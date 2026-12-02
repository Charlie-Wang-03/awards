import JSP000404Research.ThirteenPhaseData

/-! Exact C13 weighted-cover facts used in the two capacity refutations. -/

namespace JSP000404Research.ThirteenPhase

open scoped BigOperators

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def support (i : Fin 520) : Finset (Fin 182) :=
  Finset.univ.filter fun slot ↦ covers i slot = true

def eightRows : Finset (Fin 520) :=
  ([88, 89, 122, 123, 134, 135, 138, 139, 140, 141, 142, 143, 176, 177, 188, 189, 192, 193, 194,
    195, 196, 197, 208, 209, 212, 213, 214, 215, 216, 217, 220, 221, 222, 223, 224, 225, 226,
    227, 228, 229, 230, 231, 264, 265, 276, 277, 280, 281, 282, 283, 284, 285, 296, 297, 300,
    301, 302, 303, 304, 305, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 330,
    331, 334, 335, 336, 337, 338, 339, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352,
    353, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372,
    373, 374, 375, 408, 409, 420, 421, 424, 425, 426, 427, 428, 429, 440, 441, 444, 445, 446,
    447, 448, 449, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 474, 475, 478,
    479, 480, 481, 482, 483, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 500,
    501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518,
    519]).toFinset

def eightSlots : Finset (Fin 182) :=
  ([0, 1, 3, 6, 13, 14, 16, 17, 21, 22, 23, 25, 31, 33, 41, 61, 68, 69, 73, 74, 76, 77, 84, 87, 89,
    90, 91, 92, 94, 97, 104, 105, 107, 108, 112, 113, 120, 140, 148, 150, 156, 158, 159, 160,
    164, 165, 167, 168, 175, 178, 180, 181]).toFinset

def otherSlots : Finset (Fin 182) := Finset.univ \ eightSlots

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
    (∑ s ∈ group \ selected.biUnion support, slotWeight s) + 4 * selected.card =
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

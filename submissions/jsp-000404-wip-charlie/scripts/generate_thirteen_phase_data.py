"""Generate C13 catalog/cover data and specialize the checked maximality proof."""
from pathlib import Path
from generate_eleven_phase_data import catalog, orbit, vector


def main():
    rows = catalog(13)
    weights = {word: weight for rep, weight in
               ((1171, 1), (1189, 2), (1331, 2), (1355, 2), (1357, 2), (1363, 2), (1365, 2))
               for word in orbit(rep, 13)}
    slots = sorted(weights)
    assert len(rows) == 520 and len(slots) == 182 and sum(weights.values()) == 338
    assert all(sum(weights[w] for w in slots if w & p == p and not w & n) == 4 for p, n in rows)
    text = '''import JSP000404Research.SmallOddWireCapacity

/-!
# Thirteen-phase maximal rows and their weighted binary-word cover

The 520 rows split into occupied lengths eight, ten and twelve. Every row covers
weight four. The two occupied-length groups use disjoint parts of weights 78 and 260.
These definitions alone make no cardinality or geometric assertion.
-/

namespace JSP000404Research.ThirteenPhase

set_option maxRecDepth 32768

def positiveMask : Fin 520 → ℕ :=
'''
    text += vector([p for p, n in rows])+'\n\ndef negativeMask : Fin 520 → ℕ :=\n'
    text += vector([n for p, n in rows])+'\n\ndef slotMask : Fin 182 → ℕ :=\n'
    text += vector(slots)+'\n\ndef slotWeight : Fin 182 → ℕ :=\n'
    text += vector([weights[w] for w in slots])+'\n\n'
    olddata = Path('JSP000404Research/ElevenPhaseData.lean').read_text(encoding='utf-8')
    suffix = olddata[olddata.index('def row ('):]
    suffix = suffix.replace('ElevenPhase', 'ThirteenPhase').replace('198', '520')
    suffix = suffix.replace('132', '182').replace('11', '13')
    text += suffix
    Path('JSP000404Research/ThirteenPhaseData.lean').write_text(text, encoding='utf-8', newline='\n')

    oldmax = Path('JSP000404Research/ElevenPhaseMaximal.lean').read_text(encoding='utf-8')
    prefix = oldmax[:oldmax.index('-- Interleaving')]
    prefix = prefix.replace('ElevenPhase', 'ThirteenPhase').replace('Fin 11', 'Fin 13')
    prefix = prefix.replace('% 11', '% 13').replace('c.val + 10', 'c.val + 12')
    prefix += '''-- As in the eleven-phase proof, prune by local maximality before extending a prefix.
set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 8192 in
private theorem catalog_pruned : ∀ a0 a1 a2 : Option Bool, TripleValid a0 a1 a2 →
'''
    for i in range(3, 13):
        prefix += f'    ∀ a{i}, TripleValid a{i-2} a{i-1} a{i} →\n'
    prefix += '''    TripleValid a11 a12 a0 → TripleValid a12 a0 a1 →
    ∃ i : Fin 520,
      Extends ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] (row i) := by
  decide +kernel

theorem catalog_of_locally_maximal : ∀ r : Fin 13 → Option Bool, LocalValid r →
    (∀ c, r c = none → ∀ b, ¬LocalValid (Function.update r c (some b))) →
    ∃ i : Fin 520, Extends r (row i) := by
  intro r hr hm
  have ht := triple_valid_of_maximal r hr hm
  have h := catalog_pruned (r 0) (r 1) (r 2) (ht 1) (r 3) (ht 2) (r 4) (ht 3)
    (r 5) (ht 4) (r 6) (ht 5) (r 7) (ht 6) (r 8) (ht 7) (r 9) (ht 8) (r 10)
    (ht 9) (r 11) (ht 10) (r 12) (ht 11) (ht 12) (ht 0)
  have heq : ![r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7, r 8, r 9, r 10, r 11, r 12] = r := by
    funext c
    fin_cases c <;> rfl
  simpa only [heq] using h

theorem catalog_completion (r : Fin 13 → Option Bool) (hr : LocalValid r) :
    ∃ i : Fin 520, Extends r (row i) := by
  obtain ⟨s, hs, hrs, hmax⟩ := exists_locally_maximal_extension r hr
  obtain ⟨i, hsi⟩ := catalog_of_locally_maximal s hs hmax
  exact ⟨i, fun c b h ↦ hsi c b (hrs c b h)⟩

#print axioms exists_locally_maximal_extension
#print axioms catalog_completion

end JSP000404Research.ThirteenPhase
'''
    Path('JSP000404Research/ThirteenPhaseMaximal.lean').write_text(prefix, encoding='utf-8', newline='\n')
    print('Generated ThirteenPhaseData and ThirteenPhaseMaximal from the existing local proof pattern')


if __name__ == '__main__':
    main()

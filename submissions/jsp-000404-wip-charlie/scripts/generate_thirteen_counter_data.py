"""Emit C13 slot coordinates and repeated weighted counter inputs.

The emitted finite histogram statements are checked by the Lean kernel.
"""
from pathlib import Path
from generate_eleven_phase_data import orbit
from generate_thirteen_phase_propagation import vector


def main():
    weights = {word: weight for rep, weight in
               ((1171, 1), (1189, 2), (1331, 2), (1355, 2), (1357, 2), (1363, 2), (1365, 2))
               for word in orbit(rep, 13)}
    words = sorted(weights)
    eight = set(orbit(1171, 13)) | set(orbit(1331, 13))
    text = '''import JSP000404Research.ThirteenPhaseCounting
import JSP000404Research.WeightedMissingCount

/-! Exact coordinates and input multiplicities for the two C13 missing counters. -/

namespace JSP000404Research.ThirteenPhase

set_option maxRecDepth 131072
set_option maxHeartbeats 0

'''
    for name, group in [('eight', eight), ('other', set(words) - eight)]:
        slots = [i for i, word in enumerate(words) if word in group]
        inputs = [i for i, slot in enumerate(slots) for _ in range(weights[words[slot]])]
        text += f'def {name}CounterSlots : Fin {len(slots)} → Fin 182 :=\n  {vector(slots)}\n\n'
        text += f'def {name}CounterInput : Fin {len(inputs)} → Fin {len(slots)} :=\n  {vector(inputs)}\n\n'
        text += f'''theorem {name}_counter_group : ∀ i,
    {name}CounterSlots ({name}CounterInput i) ∈ {name}Slots := by decide +kernel

theorem {name}_counter_fibers : ∀ s ∈ {name}Slots,
    ((Finset.univ : Finset (Fin {len(inputs)})).filter fun i ↦
      {name}CounterSlots ({name}CounterInput i) = s).card = slotWeight s := by decide +kernel

theorem {name}_counter_slots_injective : Function.Injective {name}CounterSlots := by decide +kernel

#print axioms {name}_counter_fibers

'''
    text += 'end JSP000404Research.ThirteenPhase\n'
    Path('JSP000404Research/ThirteenPhaseCounterData.lean').write_text(text, encoding='utf-8', newline='\n')


if __name__ == '__main__':
    main()

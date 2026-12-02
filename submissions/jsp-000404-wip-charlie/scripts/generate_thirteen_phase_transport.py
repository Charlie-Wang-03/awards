"""Specialize the existing verified local-time/order transport to period thirteen.

No finite-capacity theorem is assumed: the output constructs coherent rows only.
"""
from pathlib import Path
import re


ROOT = Path('JSP000404Research')


def specialize(text):
    text = text.replace('ElevenPhase', 'ThirteenPhase')
    text = re.sub(r'\b11\b', '13', text)
    return re.sub(r'\b9\b', '11', text)


def main():
    order = specialize((ROOT / 'ElevenPhaseOrder.lean').read_text(encoding='utf-8'))
    start, stop = order.index('/-!'), order.index('namespace JSP000404Research')
    order = order[:start] + '''/-!
# Triple order after reduction to thirteen phases

The proof is the period-thirteen specialization of the existing local order argument.
It checks thirteen-phase bounds directly and does not reuse an eleven-phase bound.
-/

''' + order[stop:]
    (ROOT / 'ThirteenPhaseOrder.lean').write_text(order, encoding='utf-8', newline='\n')
    rows = specialize((ROOT / 'ElevenPhaseRows.lean').read_text(encoding='utf-8'))
    rows = rows.replace('import JSP000404Research.ThirteenPhaseCapacity',
                        'import JSP000404Research.ThirteenPhaseData')
    rows = rows.replace('eleven-phase', 'thirteen-phase')
    (ROOT / 'ThirteenPhaseRows.lean').write_text(rows, encoding='utf-8', newline='\n')
    cores = (ROOT / 'ElevenPhaseCores.lean').read_text(encoding='utf-8')
    definitions = specialize(cores[cores.index('def before'):cores.index('def core3')])
    coherence = '''import JSP000404Research.ThirteenPhaseOrder
import JSP000404Research.ThirteenPhaseData

/-! Actual shared phases and triple coherence, before any capacity assertion. -/

namespace JSP000404Research.ThirteenPhase

''' + definitions + '\nend JSP000404Research.ThirteenPhase\n'
    (ROOT / 'ThirteenPhaseCoherence.lean').write_text(coherence, encoding='utf-8', newline='\n')
    schedule = specialize((ROOT / 'ElevenPhaseSchedule.lean').read_text(encoding='utf-8'))
    schedule = schedule.replace('import JSP000404Research.ThirteenPhaseRows',
        'import JSP000404Research.ThirteenPhaseRows\nimport JSP000404Research.ThirteenPhaseCoherence')
    start, stop = schedule.index('/-!'), schedule.index('namespace JSP000404Research')
    schedule = schedule[:start] + '''/-!
# Coherent thirteen-phase rows from ordered integer times

All local event signs and all triple orders are retained. The construction assumes no
capacity result; an eventual capacity theorem must be supplied separately.
-/

''' + schedule[stop:]
    schedule = schedule.replace('theorem card_le_forty_of_ordered_times [Fintype V]',
                                'theorem exists_coherent_rows_of_ordered_times')
    schedule = schedule.replace('    Fintype.card V ≤ 40 := by', '''    ∃ r : V → Fin 13 → Option Bool, (∀ v, OddWire.PartialValid (r v)) ∧
      (∀ v w, v ≠ w → Shared (r v) (r w) (phaseOf (time v w))) ∧
      Coherent r (fun v w ↦ phaseOf (time v w)) := by''')
    schedule = schedule.replace(
        '  apply card_le_forty_of_coherent_rows r hvalid (fun v w ↦ phaseOf (time v w))',
        '  refine ⟨r, hvalid, ?_, ?_⟩')
    schedule = schedule.replace('#print axioms card_le_forty_of_ordered_times',
                                '#print axioms exists_coherent_rows_of_ordered_times')
    assert 'card_le_forty' not in schedule and '≤ 40' not in schedule
    (ROOT / 'ThirteenPhaseSchedule.lean').write_text(schedule, encoding='utf-8', newline='\n')
    print('Generated period-thirteen event/order transport without a capacity assumption')


if __name__ == '__main__':
    main()

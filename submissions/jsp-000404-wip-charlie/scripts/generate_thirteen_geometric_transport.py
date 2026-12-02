"""Specialize the existing ordered-wire and planar B5 transport to C13/B6.

These are candidate sources until all imported finite certificates and each
resulting theorem have passed Lean. No capacity assertion is added as an axiom.
"""
from pathlib import Path
import re

ROOT = Path('JSP000404Research')


def main():
    text = (ROOT / 'OrderedElevenPhase.lean').read_text(encoding='utf-8')
    text = text.replace('ElevenPhase', 'ThirteenPhase').replace('card_le_forty', 'card_le_eighty')
    text = text.replace('ThirteenPhaseSchedule', 'ThirteenPhaseScheduleCapacity')
    text = re.sub(r'\b(40|11|9|6)\b', lambda m: {'40':'80','11':'13','9':'11','6':'7'}[m[0]], text)
    text = text.replace('eleven-phase', 'thirteen-phase').replace('forty-wire', 'eighty-wire')
    (ROOT / 'OrderedThirteenPhase.lean').write_text(text, encoding='utf-8', newline='\n')
    text = (ROOT / 'PlanarElevenPhaseThreshold.lean').read_text(encoding='utf-8')
    text = text.replace('ElevenPhase', 'ThirteenPhase').replace('card_le_forty', 'card_le_eighty')
    text = text.replace('five_sixths', 'six_sevenths').replace('five-sixths', 'six-sevenths')
    text = text.replace('eleven-phase', 'thirteen-phase').replace('forty,', 'eighty,')
    text = re.sub(r'\b(40|6|5)\b', lambda m: {'40':'80','6':'7','5':'6'}[m[0]], text)
    (ROOT / 'PlanarThirteenPhaseThreshold.lean').write_text(text, encoding='utf-8', newline='\n')
    print('Generated B6 transport candidates; pending actual Lean checks')


if __name__ == '__main__':
    main()

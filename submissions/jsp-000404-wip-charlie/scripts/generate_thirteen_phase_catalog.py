"""Specialize the existing bit-mask/support bridge to the verified C13 catalog."""
from pathlib import Path
import re


def main():
    root = Path('JSP000404Research')
    text = (root / 'ElevenPhaseCatalog.lean').read_text(encoding='utf-8')
    text = text.replace('ElevenPhase', 'ThirteenPhase').replace('eleven-phase', 'thirteen-phase')
    text = text.replace('ThirteenPhaseCoverData', 'ThirteenPhaseCover')
    for before, after in ((198, 520), (132, 182), (11, 13), (12, 4)):
        text = re.sub(rf'\b{before}\b', str(after), text)
    (root / 'ThirteenPhaseCatalog.lean').write_text(text, encoding='utf-8', newline='\n')
    print('Generated C13 mask/support bridge; kernel verification remains required')


if __name__ == '__main__':
    main()

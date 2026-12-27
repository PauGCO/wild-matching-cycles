"""Measure physical Lean source, including data embedded as strings."""
from pathlib import Path
import re,sys
def stats(base):
    files=sorted((base/'src').glob('*.lean'))
    if not files:raise ValueError('Expected Lean modules under src')
    source=[p.read_bytes() for p in files]
    trees=list((base/'checks').glob('fourteen/*.tree'))
    return (len(files),sum(x.count(b'\n') for x in source),sum(map(len,source)),
            sum(p.stat().st_size for p in trees))
base=Path(__file__).resolve().parents[1]
candidate=stats(base)
baseline=stats(Path(sys.argv[1])) if len(sys.argv)>1 else (1002,961304,98674480,29481706)
for key,x,y in zip(('Modules','Lines','Lean bytes','External row-14 tree bytes'),baseline,candidate):
    delta = f'{1-y/x:>8.2%} reduction' if x else ('unchanged' if not y else 'new')
    print(f'{key:<30} {x:>11,} -> {y:>11,}   {delta}')
if baseline!=(1002,961304,98674480,29481706):print('Comparison directory differs from the v1.0.0 baseline.')

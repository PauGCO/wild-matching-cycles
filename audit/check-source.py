"""Optional read-only cross-check against the unzipped public release."""
from pathlib import Path
from hashlib import sha256
import sys
if not __debug__: raise RuntimeError("Enable assertions")
root=Path(sys.argv[1])
here=Path(__file__).parent
def read(p): return p.read_text(encoding="utf-8")
for f,h in {
 "src/FiniteXVII.lean":"d07ef8712bd3b70f919226dae56be8d3c3f3e49c1c3243d9fea2d2508d309227",
 "src/FormulaXVII.lean":"e140f8427fc15cba85c8131e737c9b2ed02f52e467a0c9c271270ca145e70e91",
 "ReviewStatement.lean":"5cabad0dc32448ff9cdfb9b687c0316cce377a5a26355c432463b1156733a256",
}.items(): assert sha256((root/f).read_bytes()).hexdigest()==h,f
s=read(here/'Statement.lean')
definitions=read(root/'src/FiniteXVII.lean').splitlines()[4:28]
assert s.splitlines()[1:25]==definitions
sig=read(root/'src/FormulaXVII.lean').splitlines()[67:71]
assert '\n'.join(sig) in s
assert s.split('def Claim : Prop :=\n')[1].split('\nend WildCycles.Finish')[0]==('  ∀ (s t : Nat), 3 ≤ s → s ≤ t →\n'+'\n'.join(sig[1:]).removesuffix(' :='))
assert '\n'.join(read(root/'ReviewStatement.lean').splitlines()[74:79]) in read(here/'CheckNumbers.lean')
print('Public definitions, conclusion and classical formula match v1.0.0.')

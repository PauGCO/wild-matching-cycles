"""Only here are the proposed thresholds compared against the enumerator."""
from csv import DictReader
from pathlib import Path
import math
rows = list(DictReader((Path(__file__).parent/'counts.csv').open()))
def ordinary(s,t):
    if s==t and s in (3,4): return 6
    if s%2: return 2*t-1
    a=t+s//2-1
    return max(a,2*s-1) if t%2 else a
def wild(s,t):
    if s==t==3: return 5
    if s==t and s%3==0: return 4*(s//3)
    return t+(s-1)//3
if not __debug__: raise RuntimeError("Enable assertions")
seen=set()
for r in rows:
    model=r['model']
    assert model in ('ordinary','wild')
    n,s,t,total,bad=[int(r[x]) for x in ('n','s','t','colourings','avoiding')]
    assert 0<=n<=8 and 3<=s<=t<=8
    assert total==2**(math.comb(n,2)-(n//2 if model=='wild' else 0))
    assert 0<=bad<=total
    assert (bad==0)==(n>=(wild if model=='wild' else ordinary)(s,t)),r
    seen.add((model,n,s,t))
assert len(seen)==len(rows)==2*9*21
print(len(seen),'comparisons passed.')
for model in ('wild','ordinary'):
    print(model, sum(int(r['colourings']) for r in rows if r['model']==model and r['s']==r['t']=='3'))

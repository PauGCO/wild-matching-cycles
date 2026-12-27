"""Short build of the uniform step, without any of the finite-base certificates.

It extracts entire declarations from the same source tree. No proof placeholders
or extra premises are generated. Use verify.sh for the global result.
"""
from pathlib import Path
import tempfile, subprocess, re, os, sys

src = Path(__file__).resolve().parents[1] / 'src'

def source(k):
    return (src / (k+'.lean')).read_text()

def seg(k,a,b):
    return '\n'.join(source(k).splitlines()[a-1:b])+'\n'

def cut(k,a,b):
    s=source(k)
    return s[s.index(a):s.index(b,s.index(a)+len(a))]

def strip(s):
    return re.sub(r'^import \w+\n','',s,flags=re.M)

def subset():
    return {
        'ClosePair': ('import Access\n'+cut('ClassicalCycles','set_option','def TwoConnected')
            +'end WildCycles.Critical\n'+strip(source('ClosePair'))),
        'PairSpacing': seg('PairSpacing',1,29)+'end WildCycles.Degree\n',
        'HarvestXVI': ('import ColdXVI\n'+seg('BlockXI',2,10)+seg('BlockXI',24,31)
            +'end WildCycles.Folds\n'+seg('BoxesXI',2,10)+seg('JamXI',20,21)
            +seg('BoxesXI',11,46)+seg('ReversedRingXI',37,47)+'end WildCycles.Track\n'
            +seg('ReductionXV',2,23)+cut('ReductionXV','theorem balances','#check sufficient')
            +'end WildCycles.Finish\n'+cut('HarvestXVI','set_option','theorem residual')
            +seg('FirstEndXVI',20,22)+'end WildCycles.Finish\n'),
        'LightXVI': 'import HarvestXVI\n'+strip(source('LightXVI')),
        'ThreeXVI': ('import SurplusXVI\n'+cut('ThreeXVI','set_option','/-- Spend a single')
            +'end WildCycles.Finish\n'),
        'SurplusXVI': (seg('SurplusXVI',1,11)+cut('SurplusXVI','structure Prepared',
            'theorem Prepared.second')+'end WildCycles.Finish\n'),
        'UniformCheck': ('import FourthXVII\nimport LabelsXVII\n'
            +seg('CriticalChoices',2,8)+cut('CriticalChoices','def ExceptionalBase','/-- The extra')
            +'end WildCycles.Degree\n'+seg('RemainingXVI',3,11)
            +cut('RemainingXVI','def RestrictedExtension','theorem sufficient16')
            +cut('FormulaXVII','theorem solveWindow','/-- Every cycle length')
            +'#check Prepared.unrestricted\n#check solveWindow\n#print axioms Finish.solveWindow\n'
            +'end WildCycles.Finish\n')
    }

def main(d):
    env=dict(os.environ,LEAN_PATH=str(d))
    selected=subset()
    done=set()
    def build(k):
        if k in done or k in ('Init','Lean'):
            return
        text=selected[k] if k in selected else source(k)
        for j in re.findall(r'^import (\w+)$',text,re.M):
            build(j)
        print('Checking '+k, flush=True)
        (d/(k+'.lean')).write_text(text)
        subprocess.run(['lean','-j1','-DElab.async=false','-DwarningAsError=true',
                        '-o',k+'.olean',k+'.lean'],cwd=d,env=env,check=True)
        done.add(k)
    print(subprocess.check_output(['lean','--version'],text=True),end='',flush=True)
    build('UniformCheck')
    if '--replay' in sys.argv:
        subprocess.run(['leanchecker','--fresh','-v','UniformCheck'],cwd=d,env=env,check=True)
    print(f'{len(done)} modules checked. This short build verifies the local result only.')

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as d:
        main(Path(d).resolve())

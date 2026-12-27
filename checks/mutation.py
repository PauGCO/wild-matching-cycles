"""One positive and one negative compiler control, run against a built project."""
from pathlib import Path
import tempfile, subprocess, os, sys, struct
def check(compiled):
    env=dict(os.environ,LEAN_PATH=str(Path(compiled).resolve()))
    with tempfile.TemporaryDirectory() as where:
        p=Path(where)
        (p/'Derived').mkdir()
        (p/'Derived'/'Smoke.names').write_text('smoke\n')
        (p/'Smoke.lean').write_text('import TermInput\nproveGroup "Smoke"\n#print axioms WildCycles.Table.Fourteen.smoke\n')
        v=[0,14]+[18*i+(i+1) for i in range(13)]+[13]+[1]+list(range(14))+list(reversed(range(14)))
        def compile(data):
            (p/'Derived'/'Smoke.terms').write_bytes(struct.pack('<'+'H'*len(data),*data))
            return subprocess.run(['lean','-j1','-DElab.async=false','-DwarningAsError=true','Smoke.lean'],cwd=p,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        good=compile(v)
        if good.returncode or 'WildCycles.Table.Fourteen.smoke' not in good.stdout:raise RuntimeError(good.stdout)
        print('Valid fourteenth-row witness accepted.')
        v[18]=0
        bad=compile(v)
        if not bad.returncode or 'kernel' not in bad.stdout or 'mismatch' not in bad.stdout:raise RuntimeError(bad.stdout)
        print('Repeated vertex rejected by the Lean kernel.')
if __name__=='__main__':check(sys.argv[1])

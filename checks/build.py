"""Clean compilation with a bounded number of workers, no Lake or network."""
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
from pathlib import Path
import tempfile,subprocess,re,os,sys
root=Path(__file__).resolve().parents[1]
src=root/'src'
def graph():
    return {p.stem:set(re.findall(r'^import ([\w.]+)$',p.read_text(),re.M))-{'Init','Lean','Lean.Elab.Command'} for p in sorted(src.glob('*.lean'))}
def order(g):
    out=[]
    while len(out)<len(g):
        ready=sorted(k for k in g if k not in out and g[k]<=set(out))
        if not ready:raise ValueError("Check imports for missing modules or loops.")
        out.extend(ready)
    return out
def run(dest,previous=None):
    g=graph()
    plan=order(g)
    jobs=int(os.getenv("JOBS","2"))
    if previous is None:
        previous={}
        print(subprocess.check_output(['lean','--version'],text=True),end='',flush=True)
    def compile(k):
        p=subprocess.run(['lean','-j1','-DmaxHeartbeats=20000000','-DElab.async=false','-DwarningAsError=true','-o',str(dest/(k+'.olean')),k+'.lean'],cwd=src,env=dict(os.environ,LEAN_PATH=str(dest)),text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if p.returncode or 'PANIC' in p.stdout or 'sorryAx' in p.stdout:
            print(p.stdout,file=sys.stderr,flush=True)
            raise RuntimeError(f'{k} failed with {p.returncode}')
        return p.stdout
    active={}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while len(previous)<len(g):
            available=[k for k in plan if k not in previous and k not in active.values() and g[k]<=previous.keys()]
            for k in available[:jobs-len(active)]:
                print('Checking '+k,flush=True)
                active[pool.submit(compile,k)]=k
            for f in wait(active,return_when=FIRST_COMPLETED).done:
                previous[active.pop(f)]=f.result()
    return previous
def report(logs):
    for k in order(graph()):print(logs[k],end='')
    print('All modules compiled successfully.')
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as d:
        results=run(Path(d))
        report(results)
        if not re.search(r"'WildCycles.Finish.finite' depends on axioms: \[propext, Classical.choice, Quot.sound\]",results['FormulaXVII']):
            raise RuntimeError('Unexpected final axiom report')
        from boundary import check
        check(Path(d))
        if os.getenv('REPLAY')=='1':
            subprocess.run(['leanchecker','--fresh','-v','FormulaXVII'],cwd=root,
                           env=dict(os.environ,LEAN_PATH=str(Path(d).resolve())),check=True)
            print('Kernel replay completed successfully.')

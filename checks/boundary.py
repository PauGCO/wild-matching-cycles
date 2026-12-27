"""Verify the frozen public claim, its three-label version and the small example."""
from pathlib import Path
import hashlib,os,re,subprocess
root=Path(__file__).resolve().parents[1]
src=root/'src'
audit=root/'audit'
def compare():
    old=(audit/'Statement.lean').read_text()
    new=(src/'FiniteXVII.lean').read_text()
    def block(txt):
        return txt[txt.index('abbrev Edges'):txt.index('∀ l, l < n →')].strip()+'\n'+next(x for x in txt.splitlines() if '∀ l, l < n →' in x)
    if block(old)!=block(new):raise RuntimeError('Changed public definitions')
    def signature(txt):
        return txt[txt.index('theorem finite ('):].split(' :=',1)[0].strip()
    if signature(old)!=signature((src/'FormulaXVII.lean').read_text()):
        raise RuntimeError('Changed theorem statement')
    for f,sha in [('ReviewStatement.lean','5cabad0dc32448ff9cdfb9b687c0316cce377a5a26355c432463b1156733a256')]:
        if hashlib.sha256((root/f).read_bytes()).hexdigest()!=sha:raise RuntimeError(f)
    print('Public definitions, finite conclusion and original review file match.',flush=True)
def check(dest):
    compare()
    env=dict(os.environ,LEAN_PATH=str(dest.resolve()))
    def run(args):
        p=subprocess.run(args,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        print(p.stdout,flush=True)
        if p.returncode or any(w in p.stdout for w in ('PANIC','sorryAx','error:')):
            raise RuntimeError(args)
        return p.stdout
    def allowed(log,decl):
        match=re.search(r"'"+re.escape(decl)+r"' depends on axioms: \[(.*?)\]",log,re.S)
        if not match or not set(x.strip() for x in match[1].split(','))<={'propext','Quot.sound','Classical.choice'}:
            raise RuntimeError('Unexpected dependencies for '+decl)
    flags=['lean','-j1','-DElab.async=false','-DwarningAsError=true']
    allowed(run(flags+['audit/K7.lean']),'SevenWitness.witness')
    review=run(flags+['ReviewStatement.lean'])
    for k in ['inhabited','exact_threshold','diagonal','comparison']:allowed(review,'Review.'+k)
    linked=run(['sh','audit/connect.sh'])
    allowed(linked,'threeLabelThreshold')
    allowed(linked,'anyMaximum')
    print('All boundary checks passed.')
if __name__=='__main__':
    import sys
    if len(sys.argv)==2:check(Path(sys.argv[1]))
    else:compare()

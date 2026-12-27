"""Verify the frozen public claim, its three-label version and the small example."""
from pathlib import Path
import hashlib, os, re, subprocess

root = Path(__file__).resolve().parents[1]

# v2.0.1 source bytes. Reject simultaneous edits and ambiguous or commented
# lookalikes even if the textual comparison below would accept them.
FROZEN = {
    'audit/Statement.lean': 'd6ba6c92ce6fca6129a5fcac167f1a24ac7e602ff2762f35ef3e1cd645decd2e',
    'src/FiniteXVII.lean': '08f3f802f6806b09ee8fb4ddfd4852bfdf1a0ad505e59a817879dcb2a56018ad',
    'src/FormulaXVII.lean': '2a6f207f1bc5c4ae89fa817701e2932b9bd0bbcd04da26a0507cac9e00fe66ea',
    'ReviewStatement.lean': '5cabad0dc32448ff9cdfb9b687c0316cce377a5a26355c432463b1156733a256',
}


def between(text, start, end):
    if text.count(start) != 1:
        raise RuntimeError(f'Expected exactly one {start!r}')
    body, delimiter, _ = text.split(start, 1)[1].partition(end)
    if not delimiter:
        raise RuntimeError(f'Missing delimiter after {start!r}')
    return body.strip()


def compare(base=root):
    files = {path: (base / path).read_bytes() for path in FROZEN}
    statement = files['audit/Statement.lean'].decode()
    model = files['src/FiniteXVII.lean'].decode()
    proof = files['src/FormulaXVII.lean'].decode()
    start = 'abbrev Edges'
    definitions = between(statement, start, 'end WildCycles.FiniteBoard')
    if definitions != between(model, start, 'variable {n m s t : Nat}'):
        raise RuntimeError('Changed public definitions')

    # The historical theorem signature in Statement.lean is a comment.
    # Compare the active proposition with the quantified type of finite.
    claim = between(statement, 'def Claim : Prop :=', 'end WildCycles.Finish')
    lead = 'theorem finite (s t : Nat) (hs : 3 ≤ s) (ht : s ≤ t) :'
    conclusion = between(proof, lead, ' :=')
    expected = '∀ (s t : Nat), 3 ≤ s → s ≤ t → ' + conclusion
    if claim.split() != expected.split():
        raise RuntimeError('Changed active Claim or theorem statement')

    for path, digest in FROZEN.items():
        if hashlib.sha256(files[path]).hexdigest() != digest:
            raise RuntimeError(f'Changed frozen file: {path}')
    print('Public definitions, active Claim, finite and review file match.', flush=True)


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

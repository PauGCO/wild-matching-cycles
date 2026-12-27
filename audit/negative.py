"""Mutation checks. Only edit temporary copies of the statement."""
from pathlib import Path
import tempfile,subprocess,os
root=Path(__file__).resolve().parent
original=(root/'Statement.lean').read_text()
mutations=[
    ('triangles-excluded','3 ≤ m ∧','4 ≤ m ∧','copy_iff'),
    ('closure-omitted','∀ i, E (v i) (v (successor i))','∀ i, i.val+1 < m → E (v i) (v (successor i))','copy_iff'),
    ('matching-too-small','maximum : ∀ x y,','maximum : ∀ x y : Fin n, x.val ≠ 0 → y.val ≠ 0 →','back'),
    ('two-cycles-required','Cycle s R ∨ Cycle t B','Cycle s R ∧ Cycle t B','sameMinimum')]
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    source=(root/'ThreeColours.lean').read_text()
    (p/'ThreeColours.lean').write_text(source)
    def lean(*args):
        return subprocess.run(['lean','-DwarningAsError=true',*args],cwd=d,
            env=dict(os.environ,LEAN_PATH=d),capture_output=True,text=True)
    for name,before,after,lemma in [('baseline','','','')]+mutations:
        if before and original.count(before)!=1: raise ValueError(before)
        text=original.replace(before,after) if before else original
        (p/'Statement.lean').write_text(text)
        build=lean('-o','Statement.olean','Statement.lean')
        if build.returncode: raise RuntimeError(build.stdout+build.stderr)
        run=lean('ThreeColours.lean')
        if not before:
            if run.returncode: raise RuntimeError(run.stdout+run.stderr)
            print('baseline passed')
            continue
        first=1+source[:source.index('theorem '+lemma)].count('\n')
        last=next((i for i,l in enumerate(source.splitlines(),1)
            if i>first and l.startswith(('theorem ', 'def '))),len(source.splitlines())+1)
        if not run.returncode or not any('ThreeColours.lean:'+str(i)+':' in run.stdout for i in range(first,last)):
            raise RuntimeError(name+run.stdout+run.stderr)
        print(name, 'rejected in',lemma)

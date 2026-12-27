"""Reproduce the full check and retain the same objects for ReviewStatement."""
from pathlib import Path
import os, subprocess, sys, tempfile
import build, mutation

if __name__ == '__main__':
    root = Path(__file__).resolve().parents[1]
    with tempfile.TemporaryDirectory() as d:
        target = Path(d).resolve()
        logs = build.run(target)
        mutation.check(target)
        build.report(logs)
        sys.stdout.flush()
        subprocess.run(['lean', '-j1', '-DElab.async=false', '-DwarningAsError=true',
                        'ReviewStatement.lean'], cwd=root, env=dict(os.environ, LEAN_PATH=str(target)),
                       stdout=sys.stderr, check=True)

"""Verify source hashes, repeat the seven Python checks and compare saved observations.
All experiments use only the standard library. This is NOT a Lean replay.
Run from the unpacked bundle or the original research checkout.
"""
import hashlib, json, subprocess, sys
from pathlib import Path

here=Path(__file__).resolve().parent
working=here.parents[3]
sha=lambda file:hashlib.sha256(file.read_bytes()).hexdigest()
def verify():
    saved=json.loads((here/'evidence.json').read_text())
    for rel,digest in saved['source_sha256'].items():
        src=working/rel
        if not src.is_file() or sha(src)!=digest:
            raise ValueError('Missing or changed snapshot file '+str(src))
    print('Source hashes verified:',len(saved['source_sha256']),flush=True)
    for rel,expect in saved['experiment_stdout'].items():
        code=working/rel
        run=subprocess.run([sys.executable,'-B',str(code)],cwd=code.parent,
                           check=True,capture_output=True,text=True)
        if code.name=='check_variations.py':
            if json.loads(run.stdout)!=json.loads((here/'results.json').read_text()):
                raise ValueError('New results differ from the reference')
        if run.stdout!=expect:
            raise ValueError('Check output changed for '+rel)
        print(code.name,'OK',flush=True)
    print('All Python checks match. Lean source references only.')
if __name__=='__main__':
    verify()

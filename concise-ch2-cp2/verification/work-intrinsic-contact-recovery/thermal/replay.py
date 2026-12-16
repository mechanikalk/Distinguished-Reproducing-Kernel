"""Detached replay using Lean, the archived terms and the contact statement."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SYS = Path(os.environ.get("CONTACT_LEAN_ROOT", "/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct")).resolve()
LEAN = SYS/'bin/lean'
DATUM = HERE.parent/'proofs/Datum.lean'
CHECKER = HERE/'CheckGrowth.lean'
PROOF = HERE/'Growth.proof.gz'

def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    pins = json.loads((HERE/'pins.json').read_text())
    for name, path in [('compiler',LEAN),('checker',CHECKER),('archive',PROOF),('statement',DATUM)]:
        require(sha(path)==pins[name],name)
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        env = {k:v for k,v in os.environ.items() if not k.startswith(('LEAN','LAKE','ELAN'))}
        env.update(LEAN_SYSROOT=str(SYS), LEAN_PATH=str(work), LEAN_NUM_THREADS='1')
        for p in (CHECKER,DATUM):
            shutil.copyfile(p,work/p.name)
        with gzip.open(PROOF,'rb') as src, (work/'Growth.proof').open('wb') as out:
            shutil.copyfileobj(src,out)
        def run(*args):
            return subprocess.check_output([str(LEAN),'-DwarningAsError=true',*args],
                cwd=work,env=env,text=True)
        require(set(run('--deps',CHECKER.name).splitlines())==
            {str(SYS/'lib/lean'/p) for p in ['Init.olean','Lean.olean']},'checker imports')
        require(run('--deps',DATUM.name).splitlines()==[str(SYS/'lib/lean/Init.olean')],'datum imports')
        run('Datum.lean','-o','Datum.olean')
        log = run('--run',CHECKER.name,'Growth.proof','Datum.olean')
        require(log==pins['output'],log)
        print(log,end='')

if __name__=='__main__':
    main()

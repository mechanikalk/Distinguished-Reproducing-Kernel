"""Detached replay using Lean and the hash-verified archived terms."""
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
CHECKER = HERE/'CheckTemperature.lean'
PROOF = HERE/'Temperature.proof.gz'

def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    pins = json.loads((HERE/'pins.json').read_text())
    for name, path in [('compiler',LEAN),('checker',CHECKER),('archive',PROOF)]:
        require(sha(path)==pins[name],name)
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        env = {k:v for k,v in os.environ.items() if not k.startswith(('LEAN','LAKE','ELAN'))}
        env.update(LEAN_SYSROOT=str(SYS), LEAN_PATH=str(work), LEAN_NUM_THREADS='1')
        shutil.copyfile(CHECKER,work/CHECKER.name)
        with gzip.open(PROOF,'rb') as src, (work/'Temperature.proof').open('wb') as out:
            shutil.copyfileobj(src,out)
        def run(*args):
            result = subprocess.run([str(LEAN),'-DwarningAsError=true',*args],
                cwd=work,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            require(result.returncode==0,result.stdout)
            return result.stdout
        require(set(run('--deps',CHECKER.name).splitlines())==
            {str(SYS/'lib/lean'/p) for p in ['Init.olean','Lean.olean']},'checker imports')
        log = run('--run',CHECKER.name,'Temperature.proof')
        require(log==pins['output'],log)
        print(log,end='',flush=True)
        bad = subprocess.run([str(LEAN),'-DwarningAsError=true','--run',CHECKER.name,
                              'Temperature.proof','--negative'],cwd=work,env=env,text=True,
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        expected='Kernel rejected Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature.obstruction:'
        require(bad.returncode!=0 and expected in bad.stdout, bad.stdout[:1000])
        print('Negative control rejected the altered proof of Temperature.obstruction')

if __name__=='__main__':
    main()

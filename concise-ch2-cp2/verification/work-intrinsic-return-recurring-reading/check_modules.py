"""Elaborate each file via its actual imports in a fresh isolated directory."""
from pathlib import Path
import tempfile, subprocess, shutil, re, argparse, sys
from replay_reading import ROOT, MODS, NS, check_paths, assemble, require, sha

def run(save):
    check_paths()
    _,roots=assemble()
    logs=[]
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        for f in ['lean.sh','lean_path.txt']:
            shutil.copyfile(ROOT/f,work/f)
        for m in MODS:
            f=m+'.lean'
            shutil.copyfile(ROOT/f,work/f)
            cmd=['sh','lean.sh','-s','131072','-o',m+'.olean',f]
            result=subprocess.run(cmd,cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            text=result.stdout
            names=[n for n,(mod,k) in roots.items() if mod==m]
            expected=['\''+NS+n+'\' does not depend on any axioms' for n in names]
            if result.returncode or text.splitlines()!=expected:
                sys.exit('Failure elaborating '+f+'\n'+text[:4000])
            row=sha((work/f).read_bytes())+'  '+f+'  '+str(len(names))
            print(row,flush=True)
            logs.append(row)
        for m in MODS:
            shutil.copyfile(work/(m+'.olean'),ROOT/(m+'.olean'))
    record='\n'.join(logs)+'\n'
    if save:
        (ROOT/'module-check.log').write_text(record)
    else:
        require((ROOT/'module-check.log').read_text()==record,'Changed module inventory')

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--save',action='store_true')
    run(ap.parse_args().save)

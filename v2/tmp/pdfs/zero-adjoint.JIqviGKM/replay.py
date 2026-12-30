import os,sys
from pathlib import Path
sys.path.insert(0,str(Path('papers/compact-dual-and-riemann/verification').resolve()))
import check_classical as c
stage=Path(__file__).resolve().parent/'build'
stage.mkdir(exist_ok=True)
if 'resume' not in sys.argv:
    c.replay(stage)
else:
    paths=[stage,c.FPL/'.lake/build/lib/lean',*sorted((c.FPL/'.lake/packages').glob('*/.lake/build/lib/lean'))]
    os.environ["LEAN_PATH"]=os.pathsep.join(map(str,paths))
    redo=False
    with c.worker() as fd:
        for p in [*c.DEPS,*c.PROOFS]:
            a=stage/(p.stem+'.olean')
            redo=redo or p in c.PROOFS or not a.is_file() or a.stat().st_mtime<p.stat().st_mtime
            if redo:
                c.check(p,stage,fd)
    print("All local proof modules checked",flush=True)

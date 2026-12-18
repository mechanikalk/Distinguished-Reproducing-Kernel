"""Optional historical extraction. Normal verification uses the portable archive."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import resource
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import verify

if __name__ == '__main__':
    base=verify.foundation()
    source=ROOT.parent/'concise-ch2-cp2/verification/work-native-incidence-height'
    spec=json.loads((source/'builds/KernelReplay/0002/inputs.json').read_text())
    verify.require(base.COMPILER==spec['compiler_sha256'],'compiler mismatch')
    g=base.guard
    fd=g.exclusive(g.LOCK)
    try:
        base.BUILD.mkdir(parents=True,exist_ok=True)
        base.prepare()
        stage=ROOT/'.build/height'
        stage.mkdir(parents=True,exist_ok=True)
        os.chdir(stage)
        paths=spec['LEAN_PATH'].split(':')
        owners=json.loads((source/'core-owners.json').read_text())['transitive_inventory']
        modules=sorted({x['module'] for x in owners if not x['module'].startswith('Init')})
        files=[next(p for d in paths if (p:=Path(d)/(m.replace('.','/')+'.olean')).is_file())
               for m in modules]
        Path('height.modules').write_text('\n'.join(str(p) for p in files))
        old=json.loads(gzip.decompress((base.ROOT/'verification/kernel.json.gz').read_bytes()))[0]
        Path('prior.names').write_text('\n'.join(n for n,*_ in old))
        state='Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.'
        targets=['joint_height_iff','power_return_iff','joint_height_recovery']
        Path('height.roots').write_text('\n'.join(state+n for n in targets))
        Path('ExtractHeight.lean').write_bytes((ROOT/'audit/ExtractHeight.lean').read_bytes())
        cmd=g.command(str(base.LEAN),[*base.FLAGS,'-R','.','ExtractHeight.lean'])
        verify.require(g.supervise(cmd,fd)==0,'extraction failed')
        raw=Path('height.export').read_bytes()
        packed=gzip.compress(raw,compresslevel=6,mtime=0)
        Path('height.gz').write_bytes(packed)
        print('raw',len(raw),hashlib.sha256(raw).hexdigest())
        print('packed',len(packed),hashlib.sha256(packed).hexdigest())
    finally:
        os.close(fd)
        print('Peak child RSS MiB',round(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss/1024**2,1))

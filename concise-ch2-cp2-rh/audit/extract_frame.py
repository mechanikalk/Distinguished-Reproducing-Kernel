"""Optional extraction of the earlier independence proofs under the pinned guard."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
import verify

ARCHIVE = '44547fe36c66f2c4e691e954ab17636499ac9bfc8050d4c2285c27fed424cfb9'
NS = 'Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.'
TARGETS = [NS+'sgl_failure', NS+'sgl_choose', NS+'sgl_every',
           'Concise.TransverseLab.Three.single_complex', 'Concise.TransverseLab.Three.growth_complex']


def main():
    base = verify.foundation()
    source = ROOT.parent/'concise-ch2-cp2/verification/work-intrinsic-return-one-contact'
    archive = source/'kernel-terms.gz'
    verify.require(base.digest(archive) == ARCHIVE, 'unexpected proof source')
    literal = (source/'ReturnSingleInput.lean').read_text().split('def datum',1)[1].split('#print')[0]
    current = (base.ROOT/'Datum.lean').read_text().split('def datum',1)[1].split('#print')[0]
    verify.require(literal.strip() == current.strip(), 'different datum')
    fd = base.guard.exclusive(base.guard.LOCK)
    try:
        base.BUILD.mkdir(exist_ok=True,parents=True)
        base.prepare()
        stage = ROOT/'.build'/'frame'
        stage.mkdir(parents=True,exist_ok=True)
        os.chdir(stage)
        with gzip.open(archive, 'rb') as src, open('old','wb') as dest:
            shutil.copyfileobj(src, dest)
        prior = json.loads(gzip.decompress((base.ROOT/'verification/kernel.json.gz').read_bytes()))[0]
        Path('prior.names').write_text('\n'.join(n for n,*_ in prior))
        Path('frame.roots').write_text('\n'.join(TARGETS))
        Path('frame.modules').write_text('old')
        script = (HERE/'ExtractHeight.lean').read_text().replace('height.', 'frame.').replace('HeightEvidence','FrameEvidence')
        Path('ExtractFrame.lean').write_text(script)
        cmd = base.guard.command(str(base.LEAN), [*base.FLAGS,'-R','.','ExtractFrame.lean'])
        verify.require(base.guard.supervise(cmd,fd) == 0,'frame extraction failed')
        raw = Path('frame.export').read_bytes()
        Path('frame.gz').write_bytes(gzip.compress(raw, compresslevel=6,mtime=0))
        print('proofs',len(raw),hashlib.sha256(raw).hexdigest())
        print('names',base.digest(Path('frame.names')))
    finally:
        os.close(fd)


if __name__ == '__main__':
    main()

"""Create a source and evidence archive and verify the extracted copy offline."""
from pathlib import Path
import re, tempfile, subprocess, sys, zipfile
from replay import ROOT, sha

paths = [p for p in ROOT.iterdir() if p.is_file() and
         p.suffix in {'.py','.lean','.md','.gz','.sh','.txt','.tsv','.log'}]
paths += [ROOT/'prior'/n for n in ['ReturnSingleInput.lean','ReturnBareInput.lean','ReturnOneInput.lean','ReturnRowInput.lean','RowObservation.lean','TransportInput.lean','PolarInput.lean','UnitInput.lean','InterInput.lean','CoordInput.lean',
          'HistoricalEqualityBoundary.lean','replay-input.txt','audit.json.gz','historical-types.json.gz',
          'coherence-history.json']]
paths += [p for p in (ROOT/'history').iterdir() if p.is_file()]
paths.extend([ROOT/'review/Orbit.lean',ROOT/'review/check.log'])
paths.extend([ROOT/'Motion.zip',ROOT/'Limits.zip',ROOT/'History.zip',ROOT/'Recovery.zip'])
files = sorted(p.relative_to(ROOT) for p in paths)
for path in files:
    if path.suffix != '.md':
        continue
    for target in re.findall(r'\]\(([^)]+)\)',(ROOT/path).read_text()):
        name,_,anchor=target.partition('#')
        assert Path(name) in files, target
        if re.fullmatch('L[0-9]+',anchor):
            assert 0<int(anchor[1:])<=len((ROOT/name).read_text().splitlines()),target

manifest = ROOT/'SHA256SUMS'
manifest.write_text(''.join(sha(ROOT/f)+'  '+str(f)+'\n' for f in files))
files.append(Path(manifest.name))
target = ROOT/'OrbitReturn.zip'
with zipfile.ZipFile(target,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for f in files:
        z.write(ROOT/f,str(f))
with tempfile.TemporaryDirectory() as tmp:
    with zipfile.ZipFile(target) as z:
        assert z.testzip() is None
        z.extractall(tmp)
    subprocess.run([sys.executable,'-B','check.py'],cwd=tmp,check=True)
print(len(files),'files in',target.name,'SHA256',sha(target))

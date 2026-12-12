from pathlib import Path
import shutil,json,hashlib
I=Path(__file__).parent;B=Path('/private/tmp/CH2RadialMoment/deps'); C=I/'Concise';C.mkdir(exist_ok=True)
for p in (B/'Concise').glob('*.olean'):
 q=C/p.name
 if not q.exists():q.symlink_to(p)
q=C/'RadialMoment.olean';shutil.copy2('/private/tmp/CH2RadialMomentIntegration/Concise/RadialMoment.olean',q)
if not(I/'Drk').exists():(I/'Drk').symlink_to(B/'Drk')
for p in B.glob('*.olean'):
 if not(I/p.name).exists():(I/p.name).symlink_to(p)
ps=[x for x in Path('/private/tmp/CH2RadialMoment/LEAN_PATH').read_text().strip().split(':') if '/.lake/packages/'in x];(I/'LEAN_PATH').write_text(':'.join([str(I),*ps]));shutil.copy2('/private/tmp/CH2RadialMoment/run.py',I/'run.py')
(I/'dependency-pins.json').write_text(json.dumps({'physical_baseline':str(B),'baseline_inventory_sha256':hashlib.sha256(Path('/private/tmp/CH2RadialMoment/pinned-local-artifacts.json').read_bytes()).hexdigest(),'radial_module_source_sha256':'55c222347d284951e12d1c361443209222f3cdbc1bed1b965a36369817947a50','radial_olean_sha256':hashlib.sha256(q.read_bytes()).hexdigest()},indent=2)+'\n')

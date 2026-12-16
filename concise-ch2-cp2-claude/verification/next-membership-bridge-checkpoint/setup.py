from pathlib import Path
import shutil,json,hashlib
I=Path('/private/tmp/CH2MembershipStructuralBridge'); I.mkdir(exist_ok=True);(I/'Concise').mkdir(exist_ok=True)
B=Path('/private/tmp/CH2RadialMoment/deps'); R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');pins={}
for p in (B/'Concise').glob('*.olean'):
 q=I/'Concise'/p.name
 if not q.exists():q.symlink_to(p)
for name in ['Drk']:
 q=I/name
 if not q.exists():q.symlink_to(B/name)
for p in B.glob('*.olean'):
 q=I/p.name
 if not q.exists():q.symlink_to(p)
overrides={'ConstructiveFormulaRoundtrip':'/private/tmp/CH2RoundtripCanonical/Concise/ConstructiveFormulaRoundtrip.olean','ConstructiveWitness':'/private/tmp/CH2WitnessRoundtrip/Candidate/Concise/ConstructiveWitness.olean','ConstructiveCertifiedSoundness':'/private/tmp/CH2EmptyInverseIntegration/Concise/ConstructiveCertifiedSoundness.olean'}
for n,p in overrides.items():
 q=I/'Concise'/(n+'.olean')
 if q.is_symlink():q.unlink()
 shutil.copy2(p,q);pins[n]={'source_artifact':p,'sha256':hashlib.sha256(q.read_bytes()).hexdigest()}
q=I/'Concise/SolutionMembership.olean'
if q.is_symlink():q.unlink()
shutil.copy2(R/'Concise/SolutionMembership.lean',I/'Concise/SolutionMembership.lean')
packages=[x for x in (Path('/private/tmp/CH2RadialMoment')/'LEAN_PATH').read_text().strip().split(':') if '/.lake/packages/' in x]
(I/'LEAN_PATH').write_text(':'.join([str(I),*packages]))
shutil.copy2('/private/tmp/CH2RadialMoment/run.py',I/'run.py')
pins['SolutionMembership_source']={'path':str(R/'Concise/SolutionMembership.lean'),'sha256':hashlib.sha256((I/'Concise/SolutionMembership.lean').read_bytes()).hexdigest()}
pins['baseline_physical_prefix']=str(B);pins['baseline_inventory_sha256']=hashlib.sha256(Path('/private/tmp/CH2RadialMoment/pinned-local-artifacts.json').read_bytes()).hexdigest()
(I/'dependency-pins.json').write_text(json.dumps(pins,indent=2)+'\n')

"""Strict code build with frozen numeral codec dependencies."""
from pathlib import Path
import hashlib,json,os,re,subprocess,sys,time
DROOT=Path(__file__).resolve().parent;J=DROOT.parent;E=J/'elaboration'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
module,attempt=sys.argv[1:]
assert re.fullmatch(r'[A-Za-z][A-Za-z0-9]*',module)
assert re.fullmatch(r'[A-Za-z0-9-]+',attempt)
D=DROOT/attempt;D.mkdir()
source=DROOT/(module+'.lean')
paths=[Path(__file__),source,E/'generic-source-cohort.json',J/'NativeJointSyntax.lean',J/'NativeJointSyntax.olean']
assert sha(E/'generic-source-cohort.json')=='0fda7c0730a6df8bec5263efdbcf9b30d03fcd49a318db88ac6673f022184c18'
for name in ['Elaboration','ElaborationCorrect','TypedMeaning','CheckedMeaning']:
 for suffix in ['.lean','.olean']:paths.append(E/('NativeJoint'+name+suffix))
paths.extend(p for p in DROOT.glob('*') if p.is_file() and p.suffix in ['.lean','.olean'] and p!=source.with_suffix('.olean'))
for name in ['NativeJointSentence','NativeJointCodecs']:
 for suffix in ['.lean','.olean']:paths.append(J/(name+suffix))
CD=J/'codec-dependencies'
manifest=json.loads((CD/'manifest.json').read_text())
paths.append(CD/'manifest.json')
for name,row in manifest['modules'].items():
 for suffix,key in [('.lean','source_sha256'),('.olean','olean_sha256')]:
  p=CD/(name.replace('.','/')+suffix)
  assert not p.is_symlink() and p.resolve().is_relative_to(CD.resolve()) and sha(p)==row[key]
  paths.append(p)
pins={str(p):sha(p) for p in paths}
(D/'inputs.json').write_text(json.dumps(pins,indent=2)+'\n')
(D/'source.lean').write_bytes(source.read_bytes())
command=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-R',str(DROOT),'-o',str(source.with_suffix('.olean')),str(source)]
started=time.monotonic()
with (D/'compile.log').open('w') as log:
 p=subprocess.run(command,cwd=DROOT,env=dict(os.environ,LEAN_PATH=':'.join(map(str,[DROOT,E,J,CD]))),stdout=log,stderr=subprocess.STDOUT)
unchanged=all(sha(Path(p))==h for p,h in pins.items())
result={'exit_code':p.returncode,'seconds':time.monotonic()-started,'command':command,'bound_inputs_unchanged':unchanged,'source_sha256':sha(source),'inputs_sha256':sha(D/'inputs.json')}
if p.returncode==0:result['artifact_sha256']=sha(source.with_suffix('.olean'))
(D/'result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result),flush=True);print((D/'compile.log').read_text()[-8000:],flush=True)
sys.exit(0 if p.returncode==0 and unchanged else 1)

from pathlib import Path
import hashlib,json
D=Path(__file__).resolve().parent;B=Path('/private/tmp/CH2DomainFrameBaseline');S=Path('/private/tmp/CH2NextLogDomain')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
b=json.loads((B/'manifest.json').read_text());assert sha(B/'manifest.json')=='c9250500ae3b0614a6aac9d8aa4591ed8dc91a3e464b271181613e4b495ad4ce'
compiled=b['compiled']
for rel,h in compiled.items():
 p=B/'compiled'/rel;assert p.is_file() and not p.is_symlink() and sha(p)==h,rel
 q=D/rel;q.parent.mkdir(parents=True,exist_ok=True)
 if not q.exists():q.symlink_to(p)
for x in ['Drk','Drk.olean']:
 q=D/x
 if not q.exists():q.symlink_to(Path('/private/tmp/CH2RadialMoment/deps')/x)
changes=[('LogDomain.lean','Concise/LogarithmDomain.lean',[('Concise.LogDomainDraft','Concise.LogarithmDomain')]),('GuardedModulus.lean','Concise/KernelModulus.lean',[('import LogDomain','import Concise.LogarithmDomain'),('Concise.GuardedModulusDraft','Concise.KernelModulus'),('LogDomainDraft.','LogarithmDomain.')])]
rows=[]
for old,new,repls in changes:
 s=(S/old).read_text();t=s
 for a,c in repls:t=t.replace(a,c)
 (D/new).write_text(t)
 rows.append({'scratch_path':str(S/old),'scratch_sha256':sha(S/old),'canonical_path':str(D/new),'canonical_sha256':sha(D/new),'replacements':repls})
(D/'preservation-map.json').write_text(json.dumps({'baseline_manifest_sha256':sha(B/'manifest.json'),'physical_compiled_verified':len(compiled),'sources':rows},indent=2)+'\n')
parts=(S/'LEAN_PATH').read_text().strip().split(':')[1:]
(D/'LEAN_PATH').write_text(':'.join([str(D),*parts])+'\n');(D/'DRAFT_LEAN_PATH').write_text((S/'LEAN_PATH').read_text())
(D/'run.py').write_text('''from pathlib import Path
import os,subprocess,time,json,sys
D=Path(__file__).resolve().parent
stem=sys.argv[1];draft=len(sys.argv)>2 and sys.argv[2]=='draft'
env=os.environ.copy();env['LEAN_PATH']=(D/('DRAFT_LEAN_PATH' if draft else 'LEAN_PATH')).read_text().strip();env['LEAN_NUM_THREADS']='1'
cmd=['/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean','-DwarningAsError=true','-o',str(D/(stem+'.olean')),str(D/(stem+'.lean'))]
t=time.time()
with (D/(stem+'.log')).open('w') as f:r=subprocess.run(cmd,cwd=D,env=env,stdout=f,stderr=subprocess.STDOUT)
(D/(stem+'-result.json')).write_text(json.dumps({'command':cmd,'returncode':r.returncode,'elapsed_seconds':time.time()-t},indent=2)+'\\n')
print((D/(stem+'.log')).read_text());print('EXIT',r.returncode);sys.exit(r.returncode)
''')
print(json.dumps(rows,indent=2));print('compiled verified',len(compiled))

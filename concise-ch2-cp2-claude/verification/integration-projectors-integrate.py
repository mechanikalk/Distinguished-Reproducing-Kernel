from pathlib import Path
import hashlib,json,re
r=Path.cwd();p=Path('/private/tmp/CH2ProjectorIntegration')
rename={'GenericTraceProjectorDraft':'GenericTraceProjectors','TraceProjectorDraft':'TraceProjectors','ClosedProjectorCyclesDraft':'ClosedProjectorCycles'}
expected={'TraceProjectorDraft':'520d1ce23658e8e129cba08e4653f01b4363d14c8ce729fe3a33a451c2a3a1bb','GenericTraceProjectorDraft':'6ed4f7a49639f1dbcd228f00fdb00075c1c96ee3c0891fbeae37bef13009456c','ClosedProjectorCyclesDraft':'c2929f8f1e198736478593ca6499d623d41bdbc9f0f43f04d617335e2a238246'}
def h(f): return hashlib.sha256(f.read_bytes()).hexdigest()
def transform(s):
 for old,new in rename.items():s=s.replace(old,new)
 return s
rows=[];decls=[]
for old in ['TraceProjectorDraft','GenericTraceProjectorDraft','ClosedProjectorCyclesDraft']:
 new=rename[old];src=r/'staging'/f'{old}.lean';dst=r/'Concise'/f'{new}.lean'
 assert h(src)==expected[old],(src,h(src))
 assert not dst.exists(),f'Unexpected existing canonical file: {dst}'
 s=src.read_text();dst.write_text(transform(s))
 assert dst.read_text()==transform(src.read_text())
 rows.append({'staged':str(src),'staged_sha256':h(src),'canonical':str(dst),'canonical_sha256':h(dst),'exact_transformation':True})
 for kind,name in re.findall(r'^(abbrev|def|theorem)\s+(\w+)',s,re.M):
  decls.append({'old':'Concise.'+old+'.'+name,'new':'Concise.'+new+'.'+name,'kind':kind})
(p/'preservation-map.json').write_text(json.dumps({'replacement_map':rename,'source_files':rows,'source_named_declarations':decls,'proof_preservation':'Byte-exact source equality after only the stated namespace/module token replacements; no proof-body or mathematical-statement changes.'},indent=2))
for row in rows:print(row['canonical'],row['canonical_sha256'])
print('source-named declarations',len(decls))

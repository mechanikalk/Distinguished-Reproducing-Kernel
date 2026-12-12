from pathlib import Path
import json,hashlib,shutil,re
T=Path(__file__).resolve().parent;R=T.parents[1];F=R/'verification/native-kernel-return-canonical-checkpoint';P=R/'verification/work-native-finite-expansions/checkpoint';C=T/'candidate'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
assert sha(F/'manifest.json')=='87fe2d5a1b3cdad390aca257f28250a2447351d7b3f185a0a16eedaef21405e9'
assert sha(P/'manifest.json')=='d9fa6fffbd1154b76dcd3ca688e9c0dc67acd22ef202299f300189344d899075'
for root in [F,P]:
 for rel,h in read(root/'manifest.json')['files'].items():assert sha(root/rel)==h,(root,rel)
co=read(P/'evidence/prototype-source-cohort.json');zmods=[r['module'] for r in co['modules']];stems=zmods+['NativeSpecificationAssembly'];mods=['Concise.'+m for m in stems]
assert len(zmods)==10 and len(stems)==11 and not C.exists();C.mkdir()
origins={}
for p in sorted((F/'candidate').rglob('*')):
 if p.is_file() and (p.suffix in ['.lean','.olean'] or p.name.endswith(('.olean.private','.olean.server'))):
  rel=p.relative_to(F/'candidate');q=C/rel;q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q);q.chmod(0o644);origins[str(rel)]={'path':str(p.relative_to(R)),'sha256':sha(p)}
old_sources={str(p.relative_to(F/'candidate')):sha(p) for p in (F/'candidate').rglob('*.lean')};assert len(old_sources)==155
main={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]};assert main==old_sources,'Current main source bytes must match frozen155; this does not assert completed main audit.'
records=[]
for stem in stems:
 p=P/('candidate' if stem in zmods else 'auxiliary')/(stem+'.lean');target=C/'Concise'/(stem+'.lean');s=re.sub(r'(?m)^import ('+'|'.join(stems)+r')$',lambda m:'import Concise.'+m.group(1),p.read_text());target.write_text(s)
 records.append({'module':'Concise.'+stem,'prototype_group':'Z10-finite-expansions' if stem in zmods else 'W1-external-specification-assembly','source':str(target.relative_to(R)),'target':'Concise/'+stem+'.lean','sha256':sha(target),'prototype_source':str(p.relative_to(R)),'prototype_source_sha256':sha(p),'prototype_artifact':str(p.with_suffix('.olean').relative_to(R)),'prototype_artifact_sha256':sha(p.with_suffix('.olean')),'stage':'staging/'+stem+'Draft.lean','source_transformation':'Only bare cohort import names gain Concise prefix; public namespaces and proof text retained.'})
p=C/'Concise.lean';lines=p.read_text().splitlines(keepends=True);idx=max(i for i,l in enumerate(lines) if l.startswith('import '))+1;lines[idx:idx]=['import '+m+'\n' for m in mods];p.write_text(''.join(lines))
stripped=''.join(l for l in p.read_text().splitlines(keepends=True) if l.strip() not in {'import '+m for m in mods});assert stripped==(F/'candidate/Concise.lean').read_text()
sources={str(p.relative_to(C)):sha(p) for p in C.rglob('*.lean')};assert len(sources)==166
assert {p for p in old_sources if sources[p]!=old_sources[p]}=={'Concise.lean'}
external=[p for p in (P/'evidence/audit/LEAN_PATH').read_text().strip().split(':') if not Path(p).is_relative_to(R/'verification')]
(T/'LEAN_PATH').write_text(':'.join([str(C),*external])+'\n')
data={'status':'private-canonical166-prepared-awaiting-strict-build-audit','before_sources':155,'source_count':166,'sources':sources,'baseline_source_sha256':old_sources,'baseline_scope':'Frozen private canonical155 artifacts; current main155 source bytes match, but completed main155 audit/finalization is not assumed. A later actual-main comparison may be needed.','parent_canonical_manifest':{'path':str((F/'manifest.json').relative_to(R)),'sha256':sha(F/'manifest.json')},'prototype_manifest':{'path':str((P/'manifest.json').relative_to(R)),'sha256':sha(P/'manifest.json')},'new_modules':mods,'prototype_groups':{'Z10':mods[:-1],'W1-auxiliary-external-assembly':mods[-1:]},'new_source_records':records,'existing_source_changes':['Concise.lean'],'umbrella_change':'Exactly11 import lines inserted at end of existing import block; no other text change.','frozen_parent_owned_count':5926,'frozen_parent_local_graph_rows':12569,'prospective_owner_counts':'Pending actual canonical environment;193 prototype owners may include shared generated names.','main_files_written':False,'original_files_written':False}
(T/'canonical-source-cohort.json').write_text(json.dumps(data,indent=2)+'\n');(T/'parent-copy-origins.json').write_text(json.dumps(origins,indent=2)+'\n');print('cohort_sha256',sha(T/'canonical-source-cohort.json'))

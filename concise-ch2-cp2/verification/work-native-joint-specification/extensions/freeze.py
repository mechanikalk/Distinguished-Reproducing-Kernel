from pathlib import Path
import json,hashlib,shutil
D=Path(__file__).resolve().parent;J=D.parent;R=J.parents[1];P=D/'checkpoint';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
review=D/'reviews/root-independent-review.json';assert sha(review)=='0feee7fa4fcd4c5dcf42c1b4a5e98150f07996a592ff9cf792c9a2727669468b';r=read(review);assert r['status']=='passed' and r['unresolved']==[]
for rel,h in r['reviewed_files'].items():assert sha(R/rel)==h,rel
co=read(D/'source-cohort.json');assert sha(D/'source-cohort.json')==r['source_cohort_sha256'];run=read(D/'audit/result.json');assert run['status']=='passed' and sha(D/'audit/result.json')==r['fresh_run_sha256'];assert read(D/'audit/summary.json')['owned_count']==381
assert not P.exists();files={};origins={}
for src in sorted(D.rglob('*')):
 if src.is_file() and not src.is_relative_to(P) and '__pycache__' not in src.parts:
  rel=Path('evidence')/src.relative_to(D);dst=P/rel;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dst);files[str(rel)]=sha(dst);origins[str(rel)]={'path':str(src),'sha256':sha(src)}
for m,row in co['modules'].items():
 for k,suffix in [('source','.lean'),('artifact','.olean')]:
  src=Path(row[k]);assert sha(src)==row[k+'_sha256'];rel=Path('modules')/(m+suffix);dst=P/rel;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dst);files[str(rel)]=sha(dst);origins[str(rel)]={'path':str(src),'sha256':sha(src)}
summary={'status':'passed-private-reviewed-prototype','modules':co['modules'],'owned_count':381,'owned_theorems':108,'axiom_distribution':{'empty':370,'propext_Quot.sound':11},'selected_routes':40,'source_cohort_sha256':r['source_cohort_sha256'],'review_sha256':sha(review),'audit_summary_sha256':sha(D/'audit/summary.json'),'scope':co['scope'],'main_integration':False,'historical_metadata_note':'Historical source-cohort/summary pending-review fields describe their creation time; this package binds subsequent completed audit and peer review without overwriting those records.'}
q=P/'summary.json';q.write_text(json.dumps(summary,indent=2)+'\n');files['summary.json']=sha(q)
manifest={'status':'passed-private-reviewed-prototype','file_count':len(files),'files':dict(sorted(files.items())),'source_origins':origins,'scope':summary['scope'],'all_attempts_preserved':True,'main_integration':False};q=P/'manifest.json';q.write_text(json.dumps(manifest,indent=2)+'\n')
for rel,h in files.items():assert sha(P/rel)==h
print(q,sha(q),len(files))

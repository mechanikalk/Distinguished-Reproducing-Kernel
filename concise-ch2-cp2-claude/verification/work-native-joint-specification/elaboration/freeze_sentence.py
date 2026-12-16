from pathlib import Path
import json,hashlib,shutil
E=Path(__file__).resolve().parent;J=E.parent;R=J.parents[1];T=R/'verification/work-native-expansion-integration';Q=E/'sentence-checkpoint';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text());assert not Q.exists()
co=read(E/'sentence-source-cohort.json');route=read(E/'sentence-audit/routes.json');assert route['status']=='passed' and route['cohort_sha256']==sha(E/'sentence-source-cohort.json');assert route['owned_count']==98 and route['selected_routes']==24
review_paths=[T/'mapping/next-joint-logic-review/sentence-source-scope-review.json',T/'mapping/next-joint-logic-review/sentence-audit-independent-review.json'];expected=['f5462e9e260310d019bdb7d3c1177744b99bbe6a1184bbf49690806ef8e0263a','decfff813077f3e3571ed39b79d5f6c9b63a7faa7c46a1a2201c2c79976cf10f']
for p,h,status in zip(review_paths,expected,['passed-independent-sentence-bridge-source-scope-review','passed-independent-auditor-policy-review']):
 assert sha(p)==h and read(p)['status']==status and read(p)['unresolved']==[]
Q.mkdir();origins={}
def copy(src,dst):
 dst=Q/dst;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,dst);assert sha(src)==sha(dst);origins[str(dst.relative_to(Q))]=str(src)
def tree(src,dst):
 for p in sorted(src.rglob('*')):
  if p.is_file():copy(p,Path(dst)/p.relative_to(src))
for row in co['modules']:
 for key,hkey in [('source','source_sha256'),('artifact','artifact_sha256')]:
  p=Path(row[key]);assert sha(p)==row[hkey];copy(p,Path('sources/elaboration')/p.name)
 for b in sorted(E.glob(row['module']+'-build-*')):tree(b,Path('builds')/b.name)
for b in [E/'ExportTypedSentence-build-1',E/'CompactSentenceProbe-build-1']:tree(b,Path('historical-staging')/b.name)
for n in ['ExportTypedSentence.lean','typed-sentence-expression.txt','CompactSentenceProbe.lean','sentence-proof-structured.txt','sentence-proof-simp.txt','source-bridge-tail.txt']:
 copy(E/n,Path('historical-staging')/n)
for n in ['sentence-source-cohort.json','generic-source-cohort.json','compile.py','compile_model.py']:
 copy(E/n,n)
copy(Path(__file__),'freeze_sentence.py');tree(E/'freeze-sentence-attempt-1','historical-freeze-attempt-1');tree(E/'sentence-audit','audit');tree(E/'sentence-audit-attempt-1','historical-audit-attempt-1')
for p in review_paths:copy(p,Path('reviews')/p.name)
rootreview=J/'sentence-review/root-independent-review.json'
if rootreview.exists():copy(rootreview,'reviews/root-independent-review.json')
upstreams={}
for p in [J/'checkpoint/manifest.json',J/'generic-checkpoint/manifest.json',J/'semantic-checkpoint/manifest.json',T/'completed-checkpoint.json']:
 assert p.exists();upstreams[str(p.relative_to(R))]=sha(p);copy(p,Path('upstream-manifests')/(p.parent.name+'-'+p.name))
summary={k:v for k,v in route.items() if k not in {'all_owned_routes','routes'}};summary.update({'new_module_count':6,'complete_literal_ast_to_source_specification':True,'generic_arbitrary_scalar_ops_reduction':True,'empty_index_allowed':True,'joint_checked_certificate_constructed':False,'joint_member_constructed':False,'foundations_eliminated':False,'upstream_checkpoints':upstreams,'independent_reviews':{str(p.relative_to(R)):sha(p) for p in review_paths},'preserved_attempts':'Four interrupted whole-expression comparisons, deterministic conversion timeouts, temporary explicit staging, first lint-only strict audit failure, and initial positive-helper/header probes are retained. Final compact staging and generic-then-concrete reduction are strictly compiled.'})
(Q/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
files={str(p.relative_to(Q)):sha(p) for p in sorted(Q.rglob('*')) if p.is_file()};manifest={'status':'passed','files':files,'source_origins':origins,'scope':'Six private literal joint-sentence interpretation modules, with exact whole original source Specification equivalence and fresh98-owned audit. No joint accepted certificate, joint member, or elimination of complex/Lean foundations. Original and main sources were not written.','new_module_count':6,'fresh_owned_count':98,'all_source_artifacts_included':True,'blanket_empty_axiom_claim':False,'main_written':False,'original_written':False};(Q/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');print(json.dumps({'path':str(Q/'manifest.json'),'manifest_sha256':sha(Q/'manifest.json'),'summary_sha256':sha(Q/'summary.json'),'files':len(files)},indent=2))

from pathlib import Path
from collections import Counter
import hashlib,json,datetime
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');D=Path('/private/tmp/CH2DomainFrameRoot')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):return json.loads(p.read_text())
specs=[
 ('frame-extension','next-frame-extension-checkpoint','036d7f49256763b8207b7587be1142427267ecc426df699cf2c9057417e564f0',52,46,7,
  ['Concise/FrameCompletionExtensionDraft.lean'],
  'Explicit complex-linear extension and inverse between calibrated vector completions r,t with r₂,t₂ nonzero; fixes every vector on the number line and transports the literal incidence recipes. Recursive Valid is retained. Existing ℂ/module arithmetic and O,X,r,O+X+r calibration remain; no arbitrary projective calibration, field reconstruction, isometry, ball preservation or internal geometric certificate.'),
 ('constructive-scope','next-constructive-scope-checkpoint','64b104a29b0a3efd4280b70b1bd7f290866242b0ae6acb162ed6b81d64549434',103,70,6,
  ['ScopeCore.lean','ScopeLegacyBridge.lean'],
  'Constructive list free-register data, closedness and exact full inherited Trace-fragment recognition, with universal all-input legacy comparisons including rejection. ScopeCore35 owned declarations are empty-axiom; legacy interface68 retain measured axioms. No canonical completeness/membership/checker caller changed; no all-language completeness, full semantic completeness without axioms, or scalar geometry elimination claim.'),
 ('bisector-descent','next-bisector-descent-checkpoint','97d28494a52605a42ffe26009fb7fae7f538be75e159a10a6b38302493e5bf30',20,15,5,
  ['BisectorDescent.lean'],
  'Complete pending source correspondence for CDI3995–3998 in the actual signed homogeneous model: literal Hermitian polynomial, exact positive triple scaling, all three projective representative equalities, actual Set Ray and focus-ray bisector. Source foci remain nonnull, test ray only nonzero (isotropic allowed). No metric/modulus characterization, whole-section theorem, internal member or empty-axiom geometry claim.')]
packages=[];allfiles=set()
for label,name,msha,n,t,k,sources,scope in specs:
 P=R/'verification'/name;mp=P/'manifest.json';rp=P/'relocation.json';m=load(mp);rel=load(rp)
 assert sha(mp)==msha==rel['manifest_sha256']
 entries=rel['files'];assert isinstance(entries,list) and entries
 assert len({e['path'] for e in entries})==len(entries)
 original_matches=0
 for e in entries:
  target=R/e['path'];assert target.resolve().is_relative_to(R.resolve()) and not target.is_symlink()
  assert sha(target)==e['sha256'];allfiles.add(e['path'])
  original=Path(e['original_path']);assert original.is_absolute() and original.exists() and sha(original)==e['sha256'];original_matches+=1
 relocation_by_path={str((R/e['path']).relative_to(P)):e['sha256'] for e in entries}
 assert relocation_by_path['manifest.json']==msha
 for p,h in m['files'].items():
  assert not Path(p).is_absolute() and (P/p).resolve().is_relative_to(P.resolve())
  assert sha(P/p)==h and relocation_by_path[p]==h
 owned=load(P/'owned-axioms.json');routes=load(P/'routes.json')
 assert len(owned)==len({x['name'] for x in owned})==n and sum(x['kind']=='theorem' for x in owned)==t
 assert len(routes)==len({x['root'] for x in routes})==k
 for route in routes:
  for p in route['required']:
   assert p['path'][0]==route['root'] and p['path'][-1]==p['target']
 if label=='constructive-scope':
  assert len([x for x in owned if x['module']=='ScopeCore'])==35
  assert all(not x['axioms'] for x in owned if x['module']=='ScopeCore')
  assert all(not x['forbidden_hits'] for x in owned)
 source_hashes={str((P/p).relative_to(R)):sha(P/p) for p in sources}
 packages.append({'id':label,'preserved_directory':str(P.relative_to(R)),
  'manifest':str(mp.relative_to(R)),'manifest_sha256':msha,
  'relocation':str(rp.relative_to(R)),'relocation_sha256':sha(rp),
  'original_manifest':next(e['original_path'] for e in entries if e['path']==str(mp.relative_to(R))),
  'source_sha256':source_hashes,'relocated_files_checked':len(entries),'original_paths_rechecked':original_matches,
  'manifest_file_entries_checked':len(m['files']),'owned_declarations':n,'owned_theorems':t,
  'axiom_histogram':dict(Counter(','.join(sorted(x['axioms'])) or '[]' for x in owned)),
  'required_forbidden_routes':k,'scope':scope,'current_stage_or_source_promotion':False,
  'evidence_sha256':{f:sha(P/f) for f in ['owned-axioms.json','routes.json','independent-source-review.json']}})
current=load(R/'verification/concise-audit.json')
assert sha(R/'verification/concise-audit.json')=='3e88dbaa483d5fc76d3a123441aa0f1bf46e45a907bcfa3b2fc7f45638f03379'
assert current['status']=='passed' and len(current['source_sha256'])==102
stages=load(R/'verification/staged-drafts.json')
assert len(stages)==80
future_hashes={h for package in packages for h in package['source_sha256'].values()}
assert not future_hashes.intersection(current['source_sha256'].values())
assert not future_hashes.intersection(s['sha256'] for s in stages)
raw=load(R/'verification/concise-dependencies-raw.json')
prefixes=('Concise.FrameCompletionExtensionDraft.','Concise.ConstructiveScopeDraft.','Concise.BisectorDescentDraft.')
assert not any(r['name'].startswith(prefixes) for r in raw)
for package in packages:
 assert all(not p.startswith('Concise/') for p in package['source_sha256'])
result={'status':'future-package-relocation-and-manifest-check-passed','time_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'root':str(R),'context_main_report_sha256':sha(R/'verification/concise-audit.json'),
 'current_main_source_count':102,'packages':packages,'unique_relocated_files_checked':len(allfiles),
 'current_staging_records_checked':80,'future_declarations_in_main_dependency_inventory':0,
 'scope':'Read-only fresh byte hashes of all three preserved manifests, every manifest artifact, every relocation record and every original private counterpart; recorded ownership, axiom histograms and required-path endpoint inventories reconciled. No Lean compilation or graph audit rerun. These remain three separately checked future packages: absent from canonical source/staging promotion and from current main theorem/ownership counts. This index is not a main final-state review.',
 'main_or_stage_changes':False,'script_sha256':sha(Path(__file__))}
output=D/'future-checkpoint-index.json';output.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'sha256':sha(output),'files':len(allfiles),'packages':[(p['id'],p['relocated_files_checked']) for p in packages]}))

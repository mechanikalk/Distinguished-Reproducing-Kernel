from pathlib import Path
from datetime import datetime, timezone
import argparse,hashlib,json
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');V=R/'verification'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
rp=V/'concise-audit.json';r=read(rp);f=read(V/'foundation-core-audit.json')
assert r['status']==f['status']=='passed'
current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}
assert len(current)==96 and r['source_sha256']==current
assert sha(R/'scripts/check_concise.py')==r['audit_script_sha256']
assert all(sha(R/p)==h for p,h in r['audit_helpers_sha256'].items())
review_path=V/'integration-soundness-consumers-manifest.json';assert sha(review_path)=='36ad7ad7b991625d2dfd3930d280ff630529df4f3906ab0f22589efb8ca9c3cf'
review=read(review_path);prepared_path=V/'integration-soundness-consumers-input-prepared-consumers.json'
assert sha(prepared_path)=='13eda998bae10a00cf4a63f13df5bf6e9ea3c9cc397da6f8ba75143f94437eec'
prepared=read(prepared_path)
assert len(prepared['files'])==11 and all(current[x['path']]==x['prepared_sha256'] for x in prepared['files'])
assert current['Concise/ConstructiveCertifiedSoundness.lean']==review['bridge_source_sha256']
assert review['owned_types_universes_preserved']==436 and review['consumer_routes_passed']==12
gate=read(V/'integration-soundness-consumers-numeric-gate-review.json');assert gate['checker_sha256']==r['audit_script_sha256']
assert len(r['certificate_route_audit'])==122 and len(r['geometric_construction_audit']['routes'])==168
checks=r['checker_replacement_audit'];assert len(checks['executables'])==27 and len(checks['equivalences'])==26
assert all(x['axioms']==[] for x in checks['executables'].values())
member=r['membership_implementation_audit'];assert len(member['definitions'])==3 and len(member['equivalences'])==5
witness=r['witness_implementation_audit'];assert len(witness['code_definitions'])==10 and len(witness['equivalences'])==10 and len(witness['witness_consumers'])==7
assert all(x['axioms']==[] for x in witness['code_definitions'].values())
numeric=r['numeric_soundness_audit'];assert len(numeric['routes'])==22
assert numeric['owned_modules']['Concise.ConstructiveSoundness']['declaration_count']==19
assert numeric['owned_modules']['Concise.ConstructiveSoundness']['axiom_union']==[]
assert numeric['owned_modules']['Concise.ConstructiveFormulaRoundtrip']['declaration_count']==58
assert set(numeric['owned_modules']['Concise.ConstructiveFormulaRoundtrip']['axiom_union'])=={'propext','Quot.sound'}
assert f['declaration_count']==549 and f['theorem_count']==186 and len(f['module_counts'])==11 and not f['axiom_union']
assert all(current[p]==h for p,h in f['source_sha256'].items())
assert r['original_snapshot']['unchanged'] and r['copied_drk_snapshot']['unchanged']
raw=read(V/'concise-dependencies-raw.json');main={x['name']:x for x in raw if x['module'] in f['module_counts']};core={x['name']:x for x in read(V/'foundation-core-axioms.json')}
assert main.keys()==core.keys() and len(main)==549
assert all(main[n]['kind']==core[n]['kind'] and main[n]['axioms']==core[n]['axioms']==[] for n in main)
newmodules={'ConstructiveSoundness':(19,19),'ConstructiveFormulaRoundtrip':(58,58),'ConstructiveCertifiedSoundness':(2,2),'HamiltonianNormalization':(29,24),'AffineStabilizerMoment':(65,52)}
for n,(owned,thms) in newmodules.items():
 rows=[x for x in raw if x['module']=='Concise.'+n];assert len(rows)==owned and sum(x['kind']=='theorem' for x in rows)==thms
ledger=read(R/'provenance/compact-dual-source-ledger.json');whole=[x for x in ledger['environments'] if x['concise_status']=='proved-in-concise'];components=sum(c.get('status')=='proved-in-concise' for x in ledger['environments'] for c in x['covered_components'])
assert len(whole)==29 and components==124
ham=next(x for x in ledger['environments'] if x['id']=='CDI:signed-moment-map-packets:proposition:hamiltonian-identity');assert ham['concise_status']=='open-to-map' and ham['covered_components']==[]
aff=next(x for x in whole if 'affine-stabilizer-moment-readout' in x['id']);assert aff['correspondence']['internal_solution_membership']['status']=='not-certified'
sa=read(V/'source-ledger-audit.json');assert sa['status']=='passed' and sa['ledger_sha256']==sha(R/'provenance/compact-dual-source-ledger.json') and sa['concise_audit_sha256']==sha(rp)
assert sa['whole_assertions_proved']==29 and sa['checked_component_records']==124 and sa['checked_correction_records']==2
assert sa['audit_script_sha256']==sha(R/'scripts/check_source_ledger.py')
changes={};stages=read(V/'staged-drafts.json');mapping={'HamiltonianNormalization':'HamiltonianNormalization','DirectSoundnessDraft':'ConstructiveSoundness','SoundnessReductionDraft':'ConstructiveSoundness','PairingRoundtripDraft':'ConstructiveFormulaRoundtrip','FormulaRoundtripDraft':'ConstructiveFormulaRoundtrip','AffineStabilizerMomentDraft':'AffineStabilizerMoment'}
assert len(stages)==57 and {Path(e['path']).stem for e in stages if 'integrated_successor' not in e}==set(mapping)
for e in stages:
 assert sha(R/e['path'])==e['sha256'];stem=Path(e['path']).stem
 if stem in mapping:
  successor='Concise/'+mapping[stem]+'.lean';e.setdefault('historical_check_status',e['status']);e.setdefault('historical_scope',e['scope']);e['status']='historical-checked-draft-with-integrated-successor';e['scope']='Historical separately checked draft with a fully audited canonical successor. Original bytes and direct-check scope remain preserved; this draft is not separately imported or counted twice.'
 else:successor=e['integrated_successor']['path']
 e['integrated_successor']={'path':successor,'source_sha256':current[successor],'verification_status':'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed','report':'verification/concise-audit.json','report_sha256':sha(rp)}
 for q in e.get('additional_integrated_successors',[]):q['source_sha256']=current[q['path']]
changes[V/'staged-drafts.json']=json.dumps(stages,indent=2)+'\n'
new={'integration-hamiltonian-normalization.json':['HamiltonianNormalization'],'integration-constructive-soundness.json':['ConstructiveSoundness'],'integration-constructive-formula-roundtrip.json':['ConstructiveFormulaRoundtrip'],'integration-affine-stabilizer-moment.json':['AffineStabilizerMoment'],'integration-soundness-consumers.json':['ConstructiveCertifiedSoundness']+[Path(x['path']).stem for x in prepared['files']]}
linked=0
for p in sorted(V.glob('integration-*.json')):
 m=read(p)
 if not isinstance(m,dict):continue
 if p.name in new:
  m.setdefault('historical_direct_check_status',m['status']);m['status']='full-main-integration-build-signature-and-exhaustive-module-owned-axiom-audit-passed';paths=['Concise/'+n+'.lean' for n in new[p.name]]
 elif 'main_integration_audit' in m:paths=list(m['main_integration_audit'].get('source_sha256',{}))
 else:continue
 m['main_integration_audit']={'status':'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed','report':'verification/concise-audit.json','report_sha256':sha(rp),'source_sha256':{q:current[q] for q in paths}}
 if 'main_integration_status' in m:m['main_integration_status']='Full combined main audit passed; see main_integration_audit.'
 if p.name=='integration-affine-stabilizer-moment.json':
  m.setdefault('historical_promotion_status',m['promotion_status']);m['promotion_status']='full-main-and-source-ledger-audits-passed; whole source correspondence proved; internal solution membership not-certified'
 changes[p]=json.dumps(m,indent=2)+'\n';linked+=1
assert linked==24

def edit(name,replacements=(),append=''):
 p=R/name;t=changes.get(p,p.read_text())
 for before,after in replacements:
  assert before in t,(name,before);t=t.replace(before,after)
 changes[p]=t+append

oldnumeric='''The pending draft `staging/DirectSoundnessDraft.lean` proves numeric
soundness directly for the complete existing proof syntax and every raw-code
pair. Its twelve owned theorem constants exclude `Classical.choice` and the
legacy checker/soundness shortcuts; `propext` and `Quot.sound` remain. Raw
acceptance yields truth of the actual decoded formula for every Nat valuation.
Designated-formula encoding round trips, canonical witness/member consumers
and geometric semantics have not been replaced by this draft. Its strict
compile, complete owned audit, routes and independent review are preserved in
`verification/staged-direct-soundness.json`. There are 53 staging records in
total: 51 integrated historical drafts and these two separately checked drafts.'''
newnumeric='''`ConstructiveSoundness` now proves soundness for the complete unchanged
arithmetic/formula/Trace proof language and arbitrary raw code pairs. All 19
owned theorem declarations have empty axiom sets. Acceptance entails truth
of the actual decoded formula at every Nat valuation; no semantic premise,
closedness restriction or narrowed syntax was added.

`ConstructiveFormulaRoundtrip` proves the direct encoding inverse for every
term, equation and formula, including arbitrary bounded binders. Its 58 owned
theorems use only `propext` and `Quot.sound`; classical choice and legacy
inverse/soundness proofs are excluded. `ConstructiveCertifiedSoundness`
combines these results for the exact designated formula. Twelve semantic
consumers now use this chain, including actual `ProofMember` soundness.
All 436 existing owned types and universes in the eleven affected modules
are preserved. Public legacy-checker hypotheses retain an explicit comparison
adapter and its foundations; actual member soundness uses the structural check
directly. The combined audit checks five soundness, three inverse, two interface
and twelve consumer routes. Lean/Nat, Mathlib-using imports, geometric semantics,
completeness and full internal geometric certification remain separate.

All 57 historical staging records have integrated successors; drafts are never
counted as additional main declarations. Evidence is preserved in
`verification/integration-constructive-soundness.json`,
`verification/integration-constructive-formula-roundtrip.json` and
`verification/integration-soundness-consumers.json`.'''
oldham='''The checked scalar draft, `staging/HamiltonianNormalization.lean`, remains
outside the main audit. It proves the signed-normalization scalar correction
and refutes only the missing-sign equality at CDI3403–3405; the whole
Hamiltonian proposition remains open. It is recorded separately in
`verification/staged-hamiltonian-normalization.json`, with no source-coverage
promotion.'''
newham='''`HamiltonianNormalization` is included in the full audit. It proves the
signed-normalization scalar correction and refutes only the printed
missing-sign equality at CDI3403–3405 using a legal noncompact normalized lift.
The whole Hamiltonian proposition remains open with no promoted components.
This is recorded as separate corrected evidence, not transferred to the
original assertion's proof status.'''
afftext='''\n`AffineStabilizerMoment` maps the complete two-clause affine stabilizer moment
readout at CDI3462–3481: the actual block-operator moment ratio and its central
radial specialization. It uses the first-linear frame pairing, actual L2 norm,
projective moment/trace and explicit nonnull guards; physical-chart guards are
derived where needed. The local signed-form convention is reconciled with the
later homogeneous form. This adds one whole source correspondence and two
components, without assuming the Hamiltonian identity. Internal certification
of the whole assertion and elimination of scalar/module foundations remain open.\n'''
owned=r['owned_declaration_audit'];deps=r['dependency_summary']
nums=[('2,359',f"{r['theorem_count']:,}"),('3,579',f"{owned['declaration_count']:,}"),('2,507',f"{owned['theorem_count']:,}"),('5,831',f"{r['import_report']['module_count']:,}"),('3,973',f"{deps['reachable_local_theorems']:,}"),('192 local modules',f"{deps['reachable_local_modules']} local modules")]
edit('README.md',nums+[('122 certificate-route and 152 construction-route','122 certificate-route and 168 construction-route'),('Twenty-eight of the 198','Twenty-nine of the 198'),('twenty-six CDI assertions','twenty-seven CDI assertions'),('28 whole mappings and 122 component records','29 whole mappings and 124 component records'),('The 51 historical drafts','The 57 historical drafts'),('All 51 historical staging records','All 57 historical staging records'),(oldnumeric,newnumeric),(oldham,newham)],afftext)
edit('docs/foundations-audit.md',[('5,831',f"{r['import_report']['module_count']:,}"),(oldnumeric,newnumeric),('Reducing axioms in existing\nsemantic soundness proofs and reducing the external scalar foundations remain\nfurther obligations.','The direct numeric soundness layer now has empty declared-axiom closures.\nReducing the remaining encoding-inverse and external scalar foundations remains\na further obligation.'),('The full soundness/completeness proofs, lower\nsyntax, Nat and kernel foundations remain.','At that checkpoint the full soundness/completeness proofs, lower\nsyntax, Nat and kernel foundations remained. The newer direct soundness audit\nbelow reduces that proof dependency; completeness, Nat and kernel foundations remain.')])
edit('docs/concise-obligations.md',[('twenty-eight full checked assertion mappings','twenty-nine full checked assertion mappings')], '\nThe full direct numeric soundness chain now has 19 owned theorems with empty\naxiom sets. Direct formula encoding inverses retain `propext` and `Quot.sound`.\nTwelve existing semantic consumers use the new soundness proof with unchanged\ntypes. This does not discharge the Lean/Nat or geometric foundations.\n'+afftext)
edit('docs/compact-dual-source-ledger.md',[('Twenty-six exact CDI assertions','Twenty-seven exact CDI assertions'),('remaining 168 CDI assertions','remaining 167 CDI assertions'),('Verification update: twenty-six CDI assertions','Verification update: twenty-seven CDI assertions'),('giving twenty-eight proved named assertions.','giving twenty-nine proved named assertions.'),('all 28 whole mappings, 122 component records and the separate cross-pole\ncorrection record.','all 29 whole mappings, 124 component records and the separate cross-pole and\nHamiltonian scalar correction records.')],afftext+'\n'+newham+'\n')
edit('docs/next-algebraic-mappings.md',[(oldnumeric,newnumeric),(oldham,newham),('All 51 historical staging records','All 57 historical staging records'),('includes axiom reduction of existing semantic soundness proofs and scalar/module reduction;','includes reduction of the remaining encoding-inverse axioms and scalar/module foundations;'),('is now a separately checked scalar correction and counterexample in\n`staging/HamiltonianNormalization.lean`; it is not a refutation of the whole','is now an integrated scalar correction and counterexample in\n`Concise/HamiltonianNormalization.lean`; it is not a refutation of the whole')],afftext)
summary={'status':'passed','time_utc':datetime.now(timezone.utc).isoformat(),'report_sha256':sha(rp),'source_sha256':current,'source_files':len(current),'public_theorems':r['theorem_count'],'owned_declarations':owned['declaration_count'],'owned_theorems':owned['theorem_count'],'foundation_modules':11,'foundation_declarations':549,'foundation_theorems':186,'certificate_routes':122,'construction_routes':168,'checker_executables':27,'checker_equivalences':26,'membership_definitions':3,'membership_equivalences':5,'witness_codes':10,'witness_equivalences':10,'witness_consumers':7,'numeric_soundness_routes':22,'empty_axiom_soundness_declarations':19,'no_choice_inverse_declarations':58,'unchanged_consumer_owned_types':436,'redirected_semantic_consumers':12,'ledger_whole':29,'ledger_components':124,'checked_corrections':2,'staged_total':57,'staged_integrated':57,'pending_staged':0,'main_linked_manifests':linked,'original_snapshot_unchanged':True,'copied_Drk_unchanged':True,'goal_status':'active','scope':'Full numeric soundness has empty declared-axiom closures; direct full formula inverse and consumer integration, affine moment source mapping and scalar correction are checked. Scalar foundations, full-datum uniqueness and whole geometric internal certification remain open.'}
changes[V/'integration-soundness-moment-reconciliation.json']=json.dumps(summary,indent=2)+'\n'
parser=argparse.ArgumentParser();parser.add_argument('--apply',action='store_true');args=parser.parse_args()
for p,t in changes.items():
 if args.apply:p.write_text(t)
print(json.dumps({'applied':args.apply,'files':len(changes),'summary':summary},indent=2))

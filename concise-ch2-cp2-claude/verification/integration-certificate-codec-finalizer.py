from pathlib import Path
from datetime import datetime,timezone
import json,hashlib,argparse,difflib
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
rp=R/'verification/concise-audit.json'; r=json.loads(rp.read_text()); f=json.loads((R/'verification/foundation-core-audit.json').read_text()); old=json.loads(Path('/private/tmp/CH2CertificateCodecBaseline/verification/concise-audit.json').read_text())
assert r['status']==f['status']=='passed'
current={str(p.relative_to(R)):sha(p) for p in [R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]}
assert r['source_sha256']==current and sha(R/'scripts/check_concise.py')==r['audit_script_sha256']
assert all(sha(R/p)==h for p,h in r['audit_helpers_sha256'].items())
assert len(r['certificate_route_audit'])==122 and len(r['geometric_construction_audit']['routes'])==137
assert len(r['checker_replacement_audit']['executables'])==25 and len(r['checker_replacement_audit']['equivalences'])==24
assert len(r['membership_implementation_audit']['definitions'])==3 and len(r['membership_implementation_audit']['equivalences'])==5
assert all(x['axioms']==[] for x in r['checker_replacement_audit']['executables'].values())
assert f['declaration_count']==549 and f['theorem_count']==186 and len(f['module_counts'])==11 and not f['axiom_union']
assert r['original_snapshot']['unchanged'] and r['copied_drk_snapshot']['unchanged']
raw=json.loads((R/'verification/concise-dependencies-raw.json').read_text()); main={x['name']:x for x in raw if x['module'] in f['module_counts']}; core={x['name']:x for x in json.loads((R/'verification/foundation-core-axioms.json').read_text())}
assert main.keys()==core.keys() and len(main)==549
assert all(main[n]['kind']==core[n]['kind'] and main[n]['axioms']==core[n]['axioms']==[] for n in main)
assert all(current[p]==h for p,h in f['source_sha256'].items())
ledger=json.loads((R/'provenance/compact-dual-source-ledger.json').read_text()); whole=[x for x in ledger['environments'] if x['concise_status']=='proved-in-concise']; components=sum(c.get('status')=='proved-in-concise' for x in ledger['environments'] for c in x['covered_components'])
assert len(whole)==27 and components==119
source_audit=json.loads((R/'verification/source-ledger-audit.json').read_text())
assert source_audit['status']=='passed' and source_audit['ledger_sha256']==sha(R/'provenance/compact-dual-source-ledger.json')
assert source_audit['concise_audit_sha256']==sha(rp) and source_audit['whole_assertions_proved']==27 and source_audit['checked_component_records']==119
assert source_audit['audit_script_sha256']==sha(R/'scripts/check_source_ledger.py')
changes={}; stages=json.loads((R/'verification/staged-drafts.json').read_text()); mapping={'ArithmeticDecoder':'ConstructiveArithmeticDecoder','FormulaDecoder':'ConstructiveFormulaDecoder','AProofDecoder':'ConstructiveAProofDecoder','NProofDecoder':'ConstructiveNProofDecoder','TraceDecoder':'ConstructiveTraceDecoder','RawCodeChecker':'ConstructiveCodeChecker','ProjectorCertificateCoreDraft':'ProjectorCertificateCore','ProjectorCertificateSemanticsDraft':'ProjectorCertificateSemantics','ProjectorCertificateSolutionDraft':'ProjectorCertificateSolution','CommutatorSpreadDraft':'CommutatorSpread'}
assert {Path(e['path']).stem for e in stages if 'integrated_successor' not in e} == set(mapping) | {'TraceEncoder'}
assert sha(R/'staging/TraceEncoder.lean')=='99f3c1c6c12e0550a14c278d4ea8e059b5521051128e4c5180dc7ffa6e19f46d'
assert sha(R/'verification/staged-trace-encoder.json')=='109787e0d8fca6713516d44cdeedb3d99b4fe3ae070e2b17878ab0e90ada7d88'
for e in stages:
 assert sha(R/e['path'])==e['sha256']
 stem=Path(e['path']).stem; prev=e.get('integrated_successor')
 if stem in mapping:
  successor='Concise/'+mapping[stem]+'.lean'; e.setdefault('historical_check_status',e['status']);e.setdefault('historical_scope',e['scope']);e['status']='historical-checked-draft-with-integrated-successor';e['scope']='Historical separately checked draft with a fully audited canonical successor. Original bytes, direct-check scope and evidence remain preserved; this draft is not separately imported or counted twice.'
 elif prev: successor=prev['path']
 else: continue
 e['integrated_successor']={'path':successor,'source_sha256':current[successor],'verification_status':'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed','report':'verification/concise-audit.json','report_sha256':sha(rp)}
 for q in e.get('additional_integrated_successors',[]): q['source_sha256']=current[q['path']]
assert len(stages)==50 and sum('integrated_successor' in e for e in stages)==49
assert [e['path'] for e in stages if 'integrated_successor' not in e]==['staging/TraceEncoder.lean']
changes[R/'verification/staged-drafts.json']=json.dumps(stages,indent=2)+'\n'
new_integrations={'integration-projector-certificates.json':['TraceProjectorData','ProjectorCertificateCore','ProjectorCertificateSemantics','ProjectorCertificateSolution','TraceProjectors'],'integration-commutator.json':['CommutatorSpread'],'integration-constructive-codecs.json':['ConstructiveArithmeticDecoder','ConstructiveFormulaDecoder','ConstructiveAProofDecoder','ConstructiveNProofDecoder','ConstructiveTraceDecoder','ConstructiveCodeChecker'],'integration-membership.json':['ConstructiveStoredFormula','SolutionMembership','MemberGeometry','CarriedCertificate','IncidenceSolution','SignedIncidenceSolution','FieldIncidenceSolution','ProjectionSolution','FoundationBoundary','PowerCertificateSolution','CompatibleCertificate']}
assert all((R/'verification'/n).is_file() for n in new_integrations)
for p in sorted((R/'verification').glob('integration-*.json')):
 m=json.loads(p.read_text())
 if not isinstance(m,dict): continue
 if p.name in new_integrations:
  m.setdefault('historical_direct_check_status',m['status']);m['status']='full-main-integration-build-signature-and-exhaustive-module-owned-axiom-audit-passed';paths=['Concise/'+n+'.lean' for n in new_integrations[p.name]]
 elif 'main_integration_audit' in m: paths=list(m['main_integration_audit'].get('source_sha256',{}))
 else: continue
 m['main_integration_audit']={'status':'full-build-signature-and-exhaustive-module-owned-axiom-audit-passed','report':'verification/concise-audit.json','report_sha256':sha(rp),'source_sha256':{q:current[q] for q in paths}}
 if 'main_integration_status' in m: m['main_integration_status']='Full combined main audit passed; see main_integration_audit.'
 changes[p]=json.dumps(m,indent=2)+'\n'
def edit(path,repls,append=''):
 p=R/path;t=p.read_text()
 for a,b in repls:
  assert a in t,(path,a);t=t.replace(a,b)
 changes[p]=t+append
owned=r['owned_declaration_audit'];deps=r['dependency_summary']
nums=[('2,144',f"{r['theorem_count']:,}"),('3,258',f"{owned['declaration_count']:,}"),('2,261',f"{owned['theorem_count']:,}"),('5,816',f"{r['import_report']['module_count']:,}"),('3,584',f"{deps['reachable_local_theorems']:,}"),('177 local modules',f"{deps['reachable_local_modules']} local modules")]
edit('README.md',nums+[
 ('ten core modules','eleven core modules'),
 ('541\ndeclarations in ten constructive modules, including 182','549\ndeclarations in eleven constructive modules, including 186'),
 ('109 certificate-route and 128 construction-route\nchecks pass, alongside 11 empty-axiom executable checker routes and nine\nuniversal checker-equivalence routes.','122 certificate-route and 137 construction-route\nchecks pass, alongside 25 empty-axiom executable checker routes and 24\nuniversal checker-equivalence routes. The actual membership implementation\nhas three definition-route checks and five unconditional equivalence checks.'),
 ('Twenty-six of the 198','Twenty-seven of the 198'),('twenty-four CDI assertions','twenty-five CDI assertions'),('26 whole mappings and 115 component records','27 whole mappings and 119 component records'),('The 39 historical drafts','The 49 historical drafts'),
 ('8 additional staging records are currently outside the main audit.','One checked Trace/list encoder staging record remains outside the main audit; canonical witness callers have not yet been changed.'),
 ('with empty axiom lists. Numeric decoding and raw-code membership remain\n  separate; the compatibility proofs still refer to the inherited checker.','with empty axiom lists. The six `ConstructiveCodecs` modules now extend this\n  through complete numeric decoding and raw acceptance. Actual `ProofMember`\n  and stored-formula decoding use the new implementations, with unconditional\n  equivalence to the previous state, admission and semantic conditions.'),
 ],append='''\nThe signed rank-one multiplication and projector-idempotence proofs now consume\naccepted finite factor certificates. `ProjectorCertificateSolution` places those\nfactor claims in the same admitted packet and exact history. The finite\narithmetic component is internally certified; the full operator proposition\nstill has external geometric semantics. `CommutatorSpread` proves the full\nfour-clause CDI commutator/spread assertion, including the compact and interior\nnoncompact formulas, with the nonnull domain retained.\n''')
edit('docs/foundations-audit.md',[
 ('5,816',f"{r['import_report']['module_count']:,}"),('ten constructive core modules','eleven constructive core modules'),('all ten constructive modules','all eleven constructive modules'),('All 541 declarations','All 549 declarations'),('including 182 theorems:','including 186 theorems:'),('5 in `OptionLeafCore`.','5 in `OptionLeafCore`; 4 in `ProjectorCertificateCore`.'),("ten core modules' owned","eleven core modules' owned"),
 ('audit. The dedicated checker-replacement audit separately enforces eleven\nempty-axiom executable roots and nine universal compatibility routes. Evidence','audit. The tree layer contributes eleven empty-axiom executable roots and nine\nuniversal compatibility routes to the combined checker audit. Evidence'),
],append='''\n`ProjectorCertificateCore` adds the exact four-factor reordering certificate\nused in the signed 3-by-3 rank-one multiplication. Its eight owned declarations\n(four theorems) independently compile with no Mathlib and empty axiom sets.\nGeneric accepted-code and same-packet membership entailments recover the actual\nmatrix identities without the old multiplication/idempotence shortcuts. The\nfull matrix propositions remain externally interpreted.\n''')
# Replace the superseded decoder status as one bounded block.
p=R/'docs/foundations-audit.md';t=changes[p];a=t.index('These tree-level replacements do not replace numeric encoders, decoders or');b=t.index('`CubicCheckerCore` isolates',a)
t=t[:a]+'''The six integrated `ConstructiveCodecs` modules preserve complete term, equation,\nformula, arithmetic-proof, quantified-proof and mutual Trace/list decoding for\nevery natural input. Structural fuel has a separately adequate budget at each\nsyntax layer. All binders, references and unsuccessful proof syntax are retained.\nThe raw checker proves Boolean equality for every proof/formula code pair.\nIts fourteen executable roots have empty axiom sets; fifteen universal\nequivalence routes are audited separately. All 114 owned declarations, including\n76 theorems, are audited; 68 have empty axiom sets. Equivalence proofs and full\nmodule imports still retain the documented standard axioms and Mathlib.\n\nActual `SolutionMembership.ProofMember` now calls the new numeric checker, and\n`ConstructiveStoredFormula` decodes the formula stored in the same actual\nsection. Unconditional equivalences preserve the entire state, valuation,\nformula view, admission, reproduction and truth conditions. A separate audit\nchecks all three definition routes exclude the inherited decoding/checking\nimplementations, and checks five compatibility routes. Full geometric membership\nis not claimed to have an empty axiom set. Trace/list witness encoders, axiom reduction of existing semantic soundness proofs,\nand the external scalar foundations remain further obligations. Evidence is\npreserved in `verification/integration-constructive-codecs.json` and\n`verification/integration-membership.json`.\n\n'''+t[b:];changes[p]=t
edit('docs/concise-obligations.md',[
 ('twenty-six full checked assertion mappings','twenty-seven full checked assertion mappings'),
 ('Ten constructive modules now compile without Mathlib/Lake; all 541 declarations (182 theorems)','Eleven constructive modules now compile without Mathlib/Lake; all 549 declarations (186 theorems)'),
 ('Complete proof-tree checkers now have eleven empty-axiom executable roots and nine universal equivalence routes; numeric-code acceptance and existing membership remain unchanged.','Complete proof-tree and arbitrary-code checkers now have 25 empty-axiom executable roots and 24 universal equivalence routes. Actual membership and stored-formula decoding use them, with three definition-route and five unconditional equivalence checks preserving the previous full state/semantic condition.'),
 ('finite power coefficient plans for each external natural exponent, and finite compatible','finite power coefficient plans for each external natural exponent, finite signed-matrix factor reordering, and finite compatible'),
])
edit('docs/compact-dual-source-ledger.md',[
 ('Twenty-four exact CDI assertions','Twenty-five exact CDI assertions'),('remaining 170 CDI assertions','remaining 169 CDI assertions'),('Verification update: twenty-four CDI assertions','Verification update: twenty-five CDI assertions'),('giving twenty-six proved named assertions.','giving twenty-seven proved named assertions.'),('all 26 whole mappings, 115 component records','all 27 whole mappings, 119 component records'),
],append='''\nCDI3264–3290 now has a complete checked commutator/spread correspondence: the\nintrinsic squared-commutator trace, signed spread, compact specialization and\ninterior-ball noncompact specialization. Arbitrary finite-dimensional Hermitian\ncarriers retain both nonnull diagonal guards; the literal signed matrix bridge\nis checked separately. Whole internal certification of this assertion remains\nopen.\n''')
edit('docs/next-algebraic-mappings.md',[],append='''\nThe subsequent combined audit integrates complete arbitrary-Nat decoders and raw\nchecking, and changes actual membership/stored decoding to those implementations\nwith unconditional equivalences. It also integrates the finite projector-factor\ncertificate and maps the full commutator/spread assertion CDI3264–3290. Earlier\ncheckpoint paragraphs above are historical. The remaining foundation work\nincludes Trace/list witness encoders, axiom reduction of the existing semantic soundness
proofs, and scalar/module reduction;\nwhole geometric internal syntax and certificates are still open.\n''')
summary={'status':'passed','time_utc':datetime.now(timezone.utc).isoformat(),'report_sha256':sha(rp),'source_sha256':current,'source_files':len(current),'public_theorems':r['theorem_count'],'owned_declarations':owned['declaration_count'],'owned_theorems':owned['theorem_count'],'foundation_modules':11,'foundation_declarations':549,'foundation_theorems':186,'certificate_routes':122,'construction_routes':137,'checker_executables':25,'checker_equivalences':24,'membership_definitions':3,'membership_equivalences':5,'ledger_whole':27,'ledger_components':119,'staged_total':50,'staged_integrated':49,'pending_staged':1,'original_snapshot_unchanged':True,'copied_Drk_unchanged':True,'goal_status':'active','scope':'Finite coefficient/factor certificates and full checked external semantic bridges; full foundations and whole-geometric internal certification remain open.'}
changes[R/'verification/integration-certificate-codec-reconciliation.json']=json.dumps(summary,indent=2)+'\n'
parser=argparse.ArgumentParser();parser.add_argument('--apply',action='store_true');args=parser.parse_args()
for p,t in changes.items():
 if args.apply:p.write_text(t)
print(json.dumps({'applied':args.apply,'files':len(changes),'summary':summary},indent=2))

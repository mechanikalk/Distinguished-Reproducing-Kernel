from pathlib import Path
import json,hashlib,re
D=Path(__file__).resolve().parent;M=D/'mapping';M.mkdir(exist_ok=True);R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
manifest=read(D/'manifest.json');ledger=read(R/'provenance/compact-dual-source-ledger.json');target=next(r for r in ledger['environments'] if r['id']=='CDI:signed-polarity-and-bisectors:proposition:projective-descent-of-bisectors');source=R/target['path'];lines=source.read_text().splitlines();N='Concise.BisectorDescent.';path='Concise/BisectorDescent.lean';text=(D/path).read_text();headers=[]
for item in read(D/'source-inventory.json'):
 name=item['name'];m=re.search(r'^(?:abbrev|def|theorem) '+re.escape(name.rsplit('.',1)[-1])+r'(?=\s|:|\()',text,re.M);assert m
 headers.append({'declaration':name,'kind':item['kind'],'path':path,'source_header':text[m.start():text.index(':=',m.start())].strip()})
spans=[]
for a,b in [(3845,3866),(3945,3964),(3995,4008)]:
 s='\n'.join(lines[a-1:b]);spans.append({'path':target['path'],'line_start':a,'line_end':b,'source_tex':s,'source_sha256':hashlib.sha256(s.encode()).hexdigest()})
internal={'status':'not-certified','formula':None,'certificate':None,'note':'No accepted source-specific ProofMember certificate for the complete geometric assertion is claimed. Complex field, conjugation, modules and actual projectivization remain inherited foundations.'}
scope='The literal signed bisector zero locus depends only on both focus rays and the test ray. Its actual Set(Projectivization Complex Homogeneous) representation agrees with every choice of nonzero representatives, including isotropic test vectors. Nonnull focus domain is retained.'
cor={'coverage':'full-named-assertion','scope':scope,'clause_mapping':[{'source_clause':'3996–3997: the polynomial zero locus depends only on [a], [b] and [x].','declarations':[{'declaration':N+'projective_descent','path':path,'line':next(x['line'] for x in read(D/'source-inventory.json') if x['name']==N+'projective_descent')}]}],'retained_assumptions':['Both concrete signed carriers Homogeneous=Fin3→Complex are quantified: compact=true uses diag(1,1,1), compact=false diag(1,-1,-1), first slot linear (3845–3866).','Original focus domain h(a,a)*h(b,b)≠0 (3947–3950) is retained as FocusDomain. Explicit a≠0 and b≠0 proof arguments form their projective points and are implied by that focus domain.','The test vector only satisfies x≠0, required for its projective point. No nonnull-test, off-diagonal-nonzero, distinctness, linear-independence or physical-ball guard is added.','Representative comparison permits every nonzero complex scale. The positive scale factor is proved from normSq, not assumed.'],'normalization':'polynomial=normSq(h(x,a))*h(b,b)−normSq(h(x,b))*h(a,a), with real norm squares cast to Complex. Under (a,b,x)→(u a,v b,w x), the exact common factor is normSq(w)*normSq(u)*normSq(v)>0.','source_definition_dependencies':[{'id':'CDI:signed-polarity-and-bisectors:definition:signed-homogeneous-carrier','path':target['path'],'lines':[3845,3866]},{'id':'CDI:signed-polarity-and-bisectors:definition:signed-bisector-polynomial','path':target['path'],'lines':[3945,3964]}],'supporting_names':[x['name'] for x in read(D/'source-inventory.json') if x['name']!=N+'projective_descent'],'unmatched_source_clauses':[],'internal_solution_membership':internal,'retained_external_inputs':['The existing complex field, conjugation, norm-square identities, module and projective quotient foundations remain external to the native arithmetic checker.','No internal full-source ProofMember certification, unitary-covariance, equal-pair-modulus or distance/tensor result is inferred.'],'scope_notes':['The bisector is a set whose two arguments are actual focus rays. Although its definition chooses representatives, bisector_mk proves agreement with every representative; zero_iff_of_projective_eq independently proves invariance under equality of all three projective classes.','The source proof scale factor and auxiliary representative equivalences support this one clause; they are not counted as separate source assertions.']}
plan={'source':target['path'],'source_sha256':sha(source),'target_original':target,'baseline_ledger_sha256':sha(R/'provenance/compact-dual-source-ledger.json'),'source_span_evidence':spans,'review_path':'verification/integration-bisector-descent-source-scope.md','review_sha256':sha(D/'source-scope.md'),'independent_review':{'preserved_path':'verification/bisector-descent-checkpoint/independent-source-review.json','sha256':sha(D/'independent-source-review.json')},'canonical_source_sha256':{path:sha(D/path)},'canonical_audit_evidence':{'preserved_path':'verification/integration-bisector-descent.json','sha256':sha(D/'manifest.json'),'status':manifest['status']},'expected_main_source_count':106,'owned_contract':read(D/'owned-contract.json'),'expected_signature_headers':headers,'required_main_routes':read(D/'main-route-config.json'),'counts_before':{'whole':32,'components':133,'corrections':3},'counts_after':{'whole':33,'components':134,'corrections':3},'endpoints':[N+'projective_descent'],'correspondence':cor,'components':[{'declaration':N+'projective_descent','scope':scope}],'internal_solution_membership':internal}
(M/'mapping-plan.json').write_text(json.dumps(plan,indent=2,ensure_ascii=False)+'\n')
old=Path('/private/tmp/CH2KernelModulusIntegration/mapping/apply_kernel_modulus_mapping.py').read_text();a=old.index("    path = ROOT / 'provenance/compact-dual-source-ledger.json'");prefix=old[:a]
prefix=prefix.replace('component mapping','whole-source mapping').replace("row's two component records and one appended ordinary-log domain issue",'one reviewed source record').replace('The unqualified whole assertion is never promoted.','The single complete bisector descent assertion is promoted only after all gates pass.')
prefix=re.sub(r"PLAN_SHA256 = '[^']+'","PLAN_SHA256 = '"+sha(M/'mapping-plan.json')+"'",prefix)
prefix=prefix.replace('== 30 and','== 20 and').replace("private['owned_theorems'] == 27", "private['owned_theorems'] == 15").replace("private['source_named_signatures'] == 26", "private['source_named_signatures'] == 16").replace("{'Concise.LogarithmDomain': 24, 'Concise.KernelModulus': 6}","{'Concise.BisectorDescent': 20}").replace("private['required_forbidden_routes'] == 10","private['required_forbidden_routes'] == 5").replace('current102-source','current106-source').replace('23 public theorems. All 26','11 public theorems. All 16').replace('including the three defs','including the five definitions/abbreviation')
suffix='''    path = ROOT / 'provenance/compact-dual-source-ledger.json'
    require(sha(path) == plan['baseline_ledger_sha256'], 'Pre-mapping ledger changed; review before applying')
    before = json.loads(path.read_text())
    require(counts(before) == plan['counts_before'], 'Unexpected pre-mapping totals')
    require(len(before['environments']) + len(before['unnumbered_assertions']) == 695, 'Source inventory changed')
    for src in before['sources']:
        require(sha(ROOT / src['path']) == src['sha256'], 'Original ledger source changed')
    indices = [i for i, e in enumerate(before['environments']) if e['id'] == plan['target_original']['id']]
    require(len(indices) == 1, 'Missing or duplicate source row')
    idx = indices[0]
    require(before['environments'][idx] == plan['target_original'], 'Reviewed open source row changed')
    original = plan['target_original']
    require(original['concise_status'] == 'open-to-map' and not original['covered_components'], 'Unexpected preexisting mapping')
    text = '\\n'.join((ROOT / original['path']).read_text().splitlines()[original['line_start']-1:original['line_end']])
    require(text == original['statement_tex'] and hashlib.sha256(text.encode()).hexdigest() == original['statement_sha256'], 'Exact named source span changed')
    for span in plan['source_span_evidence']:
        text = '\\n'.join((ROOT / span['path']).read_text().splitlines()[span['line_start']-1:span['line_end']])
        require(text == span['source_tex'] and hashlib.sha256(text.encode()).hexdigest() == span['source_sha256'], 'Exact source context changed')
    ledger = copy.deepcopy(before)
    entry = ledger['environments'][idx]
    cor = copy.deepcopy(plan['correspondence'])
    supporting = cor.pop('supporting_names')
    cor.update(locations[plan['endpoints'][0]])
    cor['declarations'] = [locations[n] for n in plan['endpoints']]
    cor['supporting_declarations'] = [locations[n] for n in supporting]
    cor['source_review'] = plan['review_path']
    cor['source_review_sha256'] = plan['review_sha256']
    cor['independent_source_review'] = copy.deepcopy(ir)
    cor['private_verification_manifest'] = evidence['preserved_path']
    cor['private_verification_manifest_sha256'] = evidence['sha256']
    cor['verification_status'] = 'full-build-and-axiom-audit-passed'
    cor['verification_report'] = 'verification/concise-audit.json'
    cor['verification_report_sha256'] = report_hash
    cor['verification_audit_started_utc'] = report['time_utc']
    cor['verification_report_status'] = 'Fresh exact-source main build, all-owned/public axioms and actual dependency routes passed; whole internal certification remains separate.'
    cor['verification_source_sha256'] = {p: current[p] for p in sorted({locations[n]['path'] for n in plan['endpoints']+supporting})}
    cor['axiom_dependencies'] = {n: report['axiom_reports'][n] for n in plan['endpoints']}
    entry['concise_status'] = 'proved-in-concise'
    entry['correspondence'] = cor
    for component in plan['components']:
        name = component['declaration']; location = locations[name]
        entry['covered_components'].append({**copy.deepcopy(component), **location,
            'status': 'proved-in-concise', 'verification_status': 'full-build-and-axiom-audit-passed',
            'verification_report_sha256': report_hash, 'verification_source_sha256': current[location['path']],
            'axioms': report['axiom_reports'][name], 'source_review': plan['review_path'],
            'source_review_sha256': plan['review_sha256'],
            'internal_solution_membership': copy.deepcopy(plan['internal_solution_membership'])})
    for key,value in original.items():
        if key not in {'concise_status','covered_components'}:
            require(entry[key] == value, 'Original source field changed: '+key)
    require(cor['internal_solution_membership']['status']=='not-certified', 'Whole internal certification must remain absent')
    require(counts(ledger) == plan['counts_after'], 'Unexpected resulting counts')
    restored = copy.deepcopy(ledger)
    restored['environments'][idx] = copy.deepcopy(before['environments'][idx])
    require(restored == before, 'Mutation beyond one reviewed source row')
    return path, ledger, report_hash

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    path, ledger, report_hash = prepare()
    if args.apply:
        path.write_text(json.dumps(ledger, indent=2, ensure_ascii=False) + '\\n')
    print(json.dumps({'applied': args.apply, 'new_whole_assertions': 1, 'new_components': 1,
        'new_correction_records': 0, 'totals': counts(ledger), 'report_sha256': report_hash,
        'next': 'Root refreshes old metadata-only evidence and runs the source checker.'}, indent=2))

if __name__ == '__main__':
    main()
'''
(M/'apply_bisector_mapping.py').write_text(prefix+suffix)
print('Prepared plan',sha(M/'mapping-plan.json'),'helper',sha(M/'apply_bisector_mapping.py'))

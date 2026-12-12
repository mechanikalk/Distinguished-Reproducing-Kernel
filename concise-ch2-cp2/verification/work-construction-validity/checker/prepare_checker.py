from pathlib import Path
import ast,copy,hashlib,json,pprint,sys
D=Path(__file__).resolve().parent
R=D.parents[2]
Q=D.parent
BASE=R/'verification/incidence-validity-baseline'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
assert sha(BASE/'manifest.json')=='ba23feb508214677e6cd3ac08f90775694cf21da4ff561028032852234f92ea3'
base=BASE/'scripts/check_concise.py'
assert sha(base)==sha(R/'scripts/check_concise.py')=='6e44e46c7802c45909b4da93ba634ee49bbfbeb29b2c4e09ca60648c698238f1'
bridge=R/'verification/incidence-validity-bridge-checkpoint'
assert sha(bridge/'manifest.json')=='999b2f304b07414e7bf118b06e33c50eeb131b9dee9503827e577e1d756fda05'
owned={row['name']:{'kind':row['kind'],'axioms':sorted(row['axioms'])} for row in read(bridge/'owned-axioms.json')}
assert len(owned)==16
forbidden=[n for n in read(bridge/'audit-summary.json')['forbidden_absent_from_all_owned'] if n.startswith(('Concise.','Drk.'))]
assert len(forbidden)==18
prototype_prefixes=['Concise.ConstructionValidityCore.','Concise.ConstructionValiditySemantics.','Concise.ConstructionValiditySolution.','_private.Concise.ConstructionValidityCore.','_private.Concise.ConstructionValiditySemantics.','_private.Concise.ConstructionValiditySolution.']
specs={row['root']:{'group':'bridge','required':[p['target'] for p in row['required_paths']],
    'forbidden':forbidden.copy(),'forbidden_prefixes':prototype_prefixes.copy(),'direct_body':[]}
    for row in read(bridge/'routes.json')}
assert len(specs)==14
specs['Concise.IncidenceValidity.division_of_formula']['forbidden'].append('Concise.IncidenceValidity.division_valid_iff_of_formula')
proposal_path=Q/'semantics/concise-preservation/gate-delta-validated.json'
assert sha(proposal_path)=='ec31152a59d1855a11674be4e9a617f43a95236ab64b05f31da4bc36c025e817'
proposal=read(proposal_path)
assert len(proposal['rows'])==23
preservation=read(Q/'semantics/concise-preservation/preservation.json')
changed=set(preservation['allowed_changed_bodies'])
assert len(changed)==5
bodies={
 'Concise.IncidenceSolution.carried_coordinates_of_formulas':['Concise.IncidenceValidity.addition_of_formula','Concise.IncidenceValidity.multiplication_of_formula'],
 'Concise.SignedIncidenceSolution.carried_coordinates_of_formulas':['Concise.IncidenceValidity.negation_of_formula','Concise.IncidenceValidity.subtraction_of_formula'],
 'Concise.FieldIncidenceSolution.carried_reciprocal_of_formula':['Concise.IncidenceValidity.reciprocal_of_formula'],
 'Concise.FieldIncidenceSolution.carried_division_of_formula':['Concise.IncidenceValidity.division_of_formula'],
 'Concise.PowerCertificateSemantics.power_valid_of_formula':['Concise.IncidenceValidity.valid_of_nonzero','Concise.PowerCertificateSemantics.power_of_formula']}
assert set(bodies)==changed
repairs={}
for row in proposal['rows']:
 root=row['root'];assert set(row['old_forbidden'])<=set(row['proposed_forbidden']);assert not row['removed_old_forbiddens']
 specs[root]={'group':'actual_proof' if root in changed else 'consumer','required':row['proposed_required'],
    'forbidden':row['proposed_forbidden'],'forbidden_prefixes':prototype_prefixes.copy(),'direct_body':bodies.get(root,[])}
 if row['removed_old_requirements']:
  assert row['path'][0]=='certificate_route_audit'
  repairs[root]={'old_required':row['old_required'],'old_forbidden':row['old_forbidden'],
      'remove':row['removed_old_requirements'],'add':row['added_requirements']}
assert len(repairs)==3 and sum(len(v['remove']) for v in repairs.values())==4
for root in changed-set(specs):
 direct=bodies[root]
 specs[root]={'group':'actual_proof','required':direct+['Concise.IncidenceValidity.valid_of_nonzero','Concise.CarriedArithmetic.carried_construction'],
   'forbidden':forbidden.copy(),'forbidden_prefixes':prototype_prefixes.copy(),'direct_body':direct}
assert len(specs)==39
sources=sorted(set(read(BASE/'manifest.json')['source_sha256'])|{'Concise/IncidenceValidity.lean'})
assert len(sources)==112
inputs={'ready':False,'pending':['Fresh full candidate graph validation and independent checker review'],
 'baseline_manifest_sha256':sha(BASE/'manifest.json'),'baseline_checker_sha256':sha(base),
 'bridge_manifest_sha256':sha(bridge/'manifest.json'),'proposal_sha256':sha(proposal_path),
 'owned':owned,'owned_forbidden':forbidden,'source_paths':sources,'specs':specs,'existing_required_repairs':repairs}
(D/'checker-inputs-candidate.json').write_text(json.dumps(inputs,indent=2)+'\n')
fmt=lambda x:pprint.pformat(x,width=105,sort_dicts=True)
template=(D/'audit-template.py.txt').read_text()
for key,value in [('__SPECS__',specs),('__EXPECTED_SOURCES__',sources),('__OWNED__',owned),('__OWNED_FORBIDDEN__',forbidden)]:template=template.replace(key,fmt(value))
s=base.read_text();marker='def geometric_construction_audit(rows):';assert s.count(marker)==1;s=s.replace(marker,template+'\n\n'+marker)
# Only these three old supplier requirements are replaced; all forbidden sets remain intact.
insert='''    # Exact former validity suppliers are replaced by existing-coefficient proof routes.
    validity_required_repairs = '''+fmt(repairs)+'''
    for endpoint, repair in validity_required_repairs.items():
        previous_required, previous_forbidden = routes[endpoint]
        if (previous_required != set(repair["old_required"]) or
                previous_forbidden != set(repair["old_forbidden"])):
            raise AuditError(f"Baseline validity gate changed before reviewed repair: {endpoint}")
        routes[endpoint] = ((previous_required - set(repair["remove"])) | set(repair["add"]),
                            previous_forbidden)
'''
a=s.index('def certificate_route_audit(');b=s.index('\ndef domain_frame_specs',a);part=s[a:b];assert part.count('    report = {}\n')==1;part=part.replace('    report = {}\n',insert+'    report = {}\n');s=s[:a]+part+s[b:]
a=s.index('def geometric_construction_audit(');b=s.index('\ndef checker_replacement_audit',a);part=s[a:b]
insert='''    # The concise bridge derives full recursive validity from nonzero output.
    for endpoint, config in incidence_validity_specs(by_name).items():
        if config["group"] != "bridge":
            continue
        if endpoint in routes:
            raise AuditError(f"Duplicate incidence-validity construction route: {endpoint}")
        routes[endpoint] = set(config["required"])
        forbidden_routes[endpoint] = config["forbidden_expanded"]
'''
assert part.count('    results = {}\n')==1;part=part.replace('    results = {}\n',insert+'    results = {}\n');s=s[:a]+part+s[b:]
marker='    (REPORTS / "concise-dependencies.json").write_text('
assert s.count(marker)==1;s=s.replace(marker,'    result["incidence_validity_audit"] = incidence_validity_audit(\n        raw_rows, result["geometric_construction_audit"], result["source_sha256"])\n'+marker)
ast.parse(s)
(D/'check_concise.py').write_text(s)
# This is intentionally an unready candidate; data and executable guards await the fresh candidate graph.
(D/'preparation-status.json').write_text(json.dumps({'status':'prepared-unready','checker_sha256':sha(D/'check_concise.py'),
 'inputs_sha256':sha(D/'checker-inputs-candidate.json'),'new_owners':16,'bridge_geometry_routes':14,
 'actual_changed_proofs':5,'affected_consumer_routes':20,'existing_required_repairs':3,'old_forbidden_removals':0},indent=2)+'\n')
print('prepared unready',sha(D/'check_concise.py'))

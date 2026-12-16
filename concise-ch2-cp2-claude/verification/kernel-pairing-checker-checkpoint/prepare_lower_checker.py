"""Stage only the reviewed lower-validity changes; final kernel cohort is unsealed."""
from pathlib import Path
import ast, hashlib, json, pprint

D = Path(__file__).resolve().parent
R = D.parents[2]
read = lambda p: json.loads(p.read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
source = (D / 'baseline/check_concise.py').read_text()
inputs = read(D / 'lower-inputs.json')
assert sha(D / 'baseline/check_concise.py') == inputs['baseline_checker_sha256']
tree = ast.parse(source)
functions = {n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
lines = source.splitlines(True)
starts = [0]
for line in lines: starts.append(starts[-1]+len(line))
def bounds(node):
    def position(line, column):
        return starts[line-1]+len(lines[line-1].encode()[:column].decode())
    return position(node.lineno,node.col_offset), position(node.end_lineno,node.end_col_offset)
def text(node):
    a,b=bounds(node); return source[a:b]
def assignment(function, name):
    return next(n for n in functions[function].body if isinstance(n,ast.Assign)
                and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id==name)
def literal(value): return pprint.pformat(value,width=110,sort_dicts=True)
old_six = ['Concise.ProjectiveArithmetic.'+n+'_valid' for n in ['add','neg','sub','mul']]
old_six += ['Concise.ProjectiveReciprocal.reciprocal_valid','Concise.ProjectiveReciprocal.division_valid']
wrappers = ['Concise.PowerCertificateSolution.checked_pointPower','Concise.PowerCertificateSolution.power_member_data']
N='Concise.IncidenceValidity.'
ops=['addition','negation','subtraction','multiplication']
accepted=[N+op+'_of_accepted' for op in ops]
formulas=[N+op+'_of_formula' for op in ops]
generic=N+'valid_of_nonzero'
old_private='_private.Concise.IncidenceValidity.0.Concise.IncidenceValidity.cross_nonzero_inputs'
new_private=old_private.replace('IncidenceValidity.0.','IncidenceValidityBase.0.',1)
preservation_dir=R/'verification/work-construction-validity/next-lower-validity-review'
contracts=read(preservation_dir/'contracts.json')
assert sha(preservation_dir/'manifest.json')==inputs['preservation_manifest']['sha256']

# Geometric requirements: replace precisely the four obsolete required suppliers.
geometry=text(functions['geometric_construction_audit'])
route_dict=assignment('geometric_construction_audit','routes').value
position=next(i for i,k in enumerate(route_dict.keys) if ast.literal_eval(k)=='Concise.ProjectiveArithmetic.arithmetic_valid')
old_pa_required=ast.literal_eval(route_dict.values[position])
new_pa_required=(old_pa_required-set(old_six))|set(accepted+formulas+[generic])
assert old_pa_required-set(new_pa_required)==set(old_six[:4])
geometry=geometry.replace(text(route_dict.values[position]),literal(new_pa_required),1)
insert='''    # Lower coefficient-derived validity also guards the preserved Number data interfaces.
    lower_old_validators = OLD_SIX
    for endpoint in LOWER_GEOMETRIC_ROOTS:
        forbidden_routes.setdefault(endpoint, set()).update(lower_old_validators)
    for endpoint in POWER_WRAPPERS:
        routes[endpoint].update({"Concise.IncidenceValidity.valid_of_nonzero",
                                 "Concise.PowerCertificateSemantics.power_valid_of_formula"})
'''.replace('OLD_SIX',literal(set(old_six))).replace('LOWER_GEOMETRIC_ROOTS',repr(['Concise.ProjectiveArithmetic.arithmetic_valid']+wrappers)).replace('POWER_WRAPPERS',repr(wrappers))
assert geometry.count('    results = {}\n')==1
geometry=geometry.replace('    results = {}\n',insert+'    results = {}\n')

# Preserve every old route and exclusion; add six explicit changed-data-proof gates.
spec_function=text(functions['incidence_validity_specs'])
spec_node=assignment('incidence_validity_specs','specs').value
old_specs=ast.literal_eval(spec_node)
for wrapper in wrappers:
    index=next(i for i,k in enumerate(spec_node.keys) if ast.literal_eval(k)==wrapper)
    config_node=spec_node.values[index]
    forbidden_node=next(v for k,v in zip(config_node.keys,config_node.values) if ast.literal_eval(k)=='forbidden')
    old_forbidden=ast.literal_eval(forbidden_node)
    replacement=sorted(set(old_forbidden)|set(old_six))
    spec_function=spec_function.replace(text(forbidden_node),literal(replacement),1)
new_specs={}
def add(root, required, direct):
    assert root not in old_specs
    new_specs[root]={'group':'lower_data','required':sorted(set(required)),
        'direct_body':sorted(set(direct)),'forbidden':sorted(old_six),
        'forbidden_prefixes':list(old_specs[N+'addition_of_formula']['forbidden_prefixes'])}
common=[generic,'Concise.CubicCheckerCore.check_sound']
add('Concise.ProjectiveArithmetic.arithmetic_valid',
    common+accepted+formulas+['Concise.ProjectiveArithmetic.valid_representatives'],
    accepted+['Concise.ProjectiveArithmetic.valid_representatives'])
for short,op in [('add','addition'),('mul','multiplication'),('neg','negation'),('sub','subtraction')]:
    add('Concise.CarriedArithmetic.state_'+short+'_model',
        common+[N+op+'_of_accepted',N+op+'_of_formula','Concise.CarriedArithmetic.carried_construction',
                'Concise.ProjectiveArithmetic.'+short+'_coordinates'],
        [N+op+'_of_accepted','Concise.CarriedArithmetic.carried_construction'])
add('Concise.CarriedArithmetic.state_arithmetic_valid',
    common+accepted+formulas+['Concise.CarriedArithmetic.carried_construction'],
    accepted+['Concise.CarriedArithmetic.carried_construction'])
assert len(new_specs)==6
marker='    for config in specs.values():\n'
assert spec_function.count(marker)==1
spec_function=spec_function.replace(marker,
    '    # Unconditional data proofs use explicit coefficient certificates; the generic bridge remains certificate-free.\n'
    '    specs.update('+literal(new_specs)+')\n'+marker)

# Split the existing exact16 contract according to the independently preserved ownership transfer.
audit=text(functions['incidence_validity_audit'])
sources_node=assignment('incidence_validity_audit','expected_sources').value
audit=audit.replace(text(sources_node),'FINAL_SOURCE_COHORT',1)
audit=audit.replace('    if set(source_paths) != set(expected_sources):',
    '    if expected_sources is None:\n'
    '        raise AuditError("Final kernel-pairing source cohort is not sealed")\n'
    '    if set(source_paths) != set(expected_sources):')
audit=audit.replace('the reviewed112 paths','the final reviewed paths')
expected_node=assignment('incidence_validity_audit','expected').value
expected=ast.literal_eval(expected_node)
split_expected={}
for old_name, spec in expected.items():
    name=new_private if old_name==old_private else old_name
    split_expected[name]={**spec,'module':('Concise.IncidenceValidityBase'
        if old_name in contracts['transferred_old_names'] else 'Concise.IncidenceValidity')}
assert len(split_expected)==16
audit=audit.replace(text(expected_node),literal(split_expected),1)
audit=audit.replace('if row["module"] == "Concise.IncidenceValidity"}',
    'if row["module"] in {"Concise.IncidenceValidityBase", "Concise.IncidenceValidity"}}')
audit=audit.replace('IncidenceValidity exact16-owner inventory differs','Split IncidenceValidity exact16-owner inventory differs')
audit=audit.replace('if (not row["axioms_audited"] or row["kind"] != required["kind"] or',
    'if (row["module"] != required["module"] or not row["axioms_audited"] or row["kind"] != required["kind"] or')
audit=audit.replace('{"bridge": 14, "actual_proof": 5, "consumer": 20}',
    '{"bridge": 14, "actual_proof": 5, "consumer": 20, "lower_data": 6}')
audit=audit.replace('        required, forbidden = set(config["required"]), config["forbidden_expanded"]',
    '        if config["group"] == "lower_data" and (row["kind"] != "theorem" or sorted(row["axioms"]) != sorted(ALLOWED)):\n'
    '            raise AuditError(f"Lower-data proof kind/axiom contract differs: {root}")\n'
    '        required, forbidden = set(config["required"]), config["forbidden_expanded"]')
audit=audit.replace('"Unchanged Number data/type dependencies; this is not the replaced power-validity proof route."',
    '"Preserved Number data interfaces now use lower coefficient-derived validity; fixed coefficient and scalar foundations remain."')
old_return='''    return {"owned_module": {"module": "Concise.IncidenceValidity", "declaration_count": len(owned),
                "axiom_union": sorted({a for row in owned.values() for a in row["axioms"]})},'''
new_return='''    if any(row["old_validity_suppliers_reached"] for row in wrapper_diagnostics.values()):
        raise AuditError("Old recipe validity reentered a strengthened power-data interface")
    owned_modules = {
        module: {"declaration_count": sum(row["module"] == module for row in owned.values()),
                 "axiom_union": sorted({a for row in owned.values() if row["module"] == module for a in row["axioms"]})}
        for module in ("Concise.IncidenceValidityBase", "Concise.IncidenceValidity")}
    if {m: row["declaration_count"] for m, row in owned_modules.items()} != {
            "Concise.IncidenceValidityBase": 11, "Concise.IncidenceValidity": 5}:
        raise AuditError("Incidence-validity ownership split differs")
    return {"owned_module": {"module": "Concise.IncidenceValidity", **owned_modules["Concise.IncidenceValidity"]},
            "owned_modules": owned_modules, "owned_declaration_count": len(owned),
            "private_helper_scope": "One private helper moved to Base and re-elaborated with11 fewer norm/topology references, not an identical proof body; full compiled preservation and focused AX evidence are independently frozen in manifest7c2e42830270db9b9b0545d8da948ecf081f8e7290af244ffc29eb4386131eab.",'''
assert old_return in audit
audit=audit.replace(old_return,new_return)
audit=audit.replace('Broad power-data wrappers retain the separately reported old-validator dependencies through unchanged Number machinery; global supplier elimination is not claimed.',
    'The two preserved power-data interfaces and six lower data proofs now avoid the old six recipe validators; fixed coefficient certificates remain suppliers of unconditional data proofs, and global supplier elimination is not claimed.')

edits=[]
for name,replacement in [('geometric_construction_audit',geometry),('incidence_validity_specs',spec_function),('incidence_validity_audit',audit)]:
    a,b=bounds(functions[name]);edits.append((a,b,replacement))
for a,b,replacement in sorted(edits,reverse=True):source=source[:a]+replacement+source[b:]
marker='ALLOWED = {"propext", "Classical.choice", "Quot.sound"}\n'
assert source.count(marker)==1
source=source.replace(marker,marker+'# Filled only after the complete canonical pairing graph and owned-AX contract are reviewed.\nFINAL_SOURCE_COHORT = None\n',1)
new_tree=ast.parse(source)
new_functions={n.name:n for n in new_tree.body if isinstance(n,ast.FunctionDef)}
allowed={'geometric_construction_audit','incidence_validity_specs','incidence_validity_audit'}
assert functions.keys()==new_functions.keys()
for name,node in functions.items():
    if name not in allowed:assert ast.dump(node)==ast.dump(new_functions[name]),name
(D/'check_concise.lower-staged.py').write_text(source)
(D/'lower-checker-contract.json').write_text(json.dumps({
    'status':'staged-lower-delta-final-kernel-contract-pending','ready':False,
    'baseline_checker_sha256':inputs['baseline_checker_sha256'],
    'staged_checker_sha256':sha(D/'check_concise.lower-staged.py'),
    'modified_functions':sorted(allowed),'other_function_asts_identical':True,
    'old_pa_required':sorted(old_pa_required),'new_pa_required':sorted(new_pa_required),
    'new_lower_data_specs':new_specs,'split_owned_contract':split_expected,
    'compiled_preservation_manifest':inputs['preservation_manifest'],
    'power_data_wrappers_strengthened':wrappers,
    'final_source_cohort':None,'final_kernel_owned_contract':None,
    'scope':'No old forbidden guard removed. The source cohort is deliberately unsealed and blocks full checker execution. No fresh AX preflight is claimed from metadata-only graph replay.'},indent=2)+'\n')
print('Staged three-function lower delta; all other function ASTs preserved; final cohort unset.')

"""Bounded successor assembly. Default output is unsealed and fails closed."""
from pathlib import Path
import argparse, ast, hashlib, json, pprint
D = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
literal = lambda x: pprint.pformat(x, width=110, sort_dicts=True)
parser = argparse.ArgumentParser()
parser.add_argument('--sealed', action='store_true')
args = parser.parse_args()
source = (D / 'baseline/check_concise.py').read_text()
assert sha(D / 'baseline/check_concise.py') == 'b64582014739d446ad155a07a6196af3213ee0a7c0ae9dfbe65e3d664d351d18'
before = ast.parse(source)
assignments = {n.targets[0].id: n for n in before.body if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name)}
core_modules = ['Concise.' + name for name in ['NativeGeometryCore', 'NativeQuadranceCore', 'NativeGeometryCodecs']]
constants = {name: None for name in ['NATIVE_GEOMETRY_ROUTE_SPECS', 'NATIVE_GEOMETRY_OWNED', 'NATIVE_GEOMETRY_MODULE_EXCLUSIONS', 'NATIVE_GEOMETRY_CENSUS', 'NATIVE_GEOMETRY_IMPORTED_EVIDENCE', 'NATIVE_GEOMETRY_SCOPE']}
constants['NATIVE_GEOMETRY_CORE_MODULES'] = core_modules
constants['NATIVE_GEOMETRY_CORE_PUBLIC_THEOREMS'] = None
replacements = {}
if args.sealed:
    contract = json.loads((D / 'native-final-contract.json').read_text())
    assert contract['status'] == 'sealed-canonical-contract'
    assert contract['baseline_checker_sha256'] == sha(D / 'baseline/check_concise.py')
    assert contract['template_sha256'] == sha(D / 'native-audit-template.pyfrag')
    for name, digest in contract['inputs_sha256'].items():
        assert sha(D.parent / name) == digest, name
    constants.update({
        'NATIVE_GEOMETRY_ROUTE_SPECS': contract['route_specs'],
        'NATIVE_GEOMETRY_OWNED': contract['new_owned_contract'],
        'NATIVE_GEOMETRY_MODULE_EXCLUSIONS': contract['module_exclusions'],
        'NATIVE_GEOMETRY_CENSUS': contract['census'],
        'NATIVE_GEOMETRY_IMPORTED_EVIDENCE': contract['frozen_full_imported_route_evidence'],
        'NATIVE_GEOMETRY_SCOPE': contract['scope'],
        'NATIVE_GEOMETRY_CORE_PUBLIC_THEOREMS': sorted(name for name, spec in contract['new_owned_contract'].items()
            if spec['module'] in core_modules and spec['kind'] == 'theorem' and name.startswith('Concise.')),
    })
    replacements.update({'FINAL_SOURCE_COHORT': sorted(contract['sources_sha256']), 'KERNEL_PAIRING_CENSUS': contract['census']})
lines = source.splitlines(keepends=True)
for name in sorted(replacements, key=lambda name: assignments[name].lineno, reverse=True):
    node = assignments[name]
    lines[node.lineno-1:node.end_lineno] = [name + ' = ' + literal(replacements[name]) + '\n']
source = ''.join(lines)
marker = 'INVENTORY = """import Concise\n'
assert source.count(marker) == 1
source = source.replace(marker, ''.join(name + ' = ' + literal(value) + '\n' for name, value in constants.items()) + marker, 1)
marker = 'def geometric_construction_audit(rows):\n'
assert source.count(marker) == 1
source = source.replace(marker, (D / 'native-audit-template.pyfrag').read_text() + '\n\n' + marker, 1)
a = source.index(marker); b = source.index('\ndef checker_replacement_audit(', a)
geometry = source[a:b]
marker = '    results = {}\n'
assert geometry.count(marker) == 1
geometry = geometry.replace(marker, '''    # Full native geometric formulas have their own reviewed proof directions.
    for endpoint, config in native_geometry_specs(by_name).items():
        if config.get("diagnostic_only", False):
            continue
        if endpoint in routes:
            raise AuditError(f"Duplicate native geometry construction route: {endpoint}")
        routes[endpoint] = set(config["required"])
        forbidden_routes[endpoint] = config["forbidden_expanded"]
''' + marker, 1)
source = source[:a] + geometry + source[b:]
marker = '''    result["kernel_pairing_audit"] = kernel_pairing_audit(
        raw_rows, result["geometric_construction_audit"], result["source_sha256"])
'''
assert source.count(marker) == 1
source = source.replace(marker, marker + '''    result["native_geometry_audit"] = native_geometry_audit(
        raw_rows, result["geometric_construction_audit"], result["source_sha256"])
''', 1)
# Legacy namespace invariants stay byte-identical. New core classification uses
# actual canonical ownership: semantic-generated eq lemmas can share core names.
marker = 'def audit(result, log):\n'
assert source.count(marker) == 1
source = source.replace(marker, marker + '''    if NATIVE_GEOMETRY_CORE_PUBLIC_THEOREMS is None:
        raise AuditError("Native geometry canonical ownership contract is unsealed")
''', 1)
marker = '        if name.startswith(CORE_PREFIXES) and axioms:\n'
assert source.count(marker) == 1
source = source.replace(marker, '        if (name.startswith(CORE_PREFIXES) or name in NATIVE_GEOMETRY_CORE_PUBLIC_THEOREMS) and axioms:\n', 1)
marker = '                    if name.startswith(CORE_PREFIXES)}\n'
assert source.count(marker) == 1
source = source.replace(marker, '                    if name.startswith(CORE_PREFIXES) or name in NATIVE_GEOMETRY_CORE_PUBLIC_THEOREMS}\n', 1)
marker = '        if row["module"] + "." in CORE_PREFIXES and row["axioms"]:\n'
assert source.count(marker) == 1
source = source.replace(marker, '        if (row["module"] + "." in CORE_PREFIXES or row["module"] in NATIVE_GEOMETRY_CORE_MODULES) and row["axioms"]:\n', 1)
marker = '    result["core_axiom_union"] = sorted({a for axes in core_reports.values() for a in axes})\n'
assert source.count(marker) == 1
source = source.replace(marker, marker + '''    result["native_core_public_ownership"] = {
        "modules": NATIVE_GEOMETRY_CORE_MODULES,
        "public_theorem_count": len(NATIVE_GEOMETRY_CORE_PUBLIC_THEOREMS),
        "scope": "New native core checks follow exact canonical module ownership; legacy namespace checks remain unchanged. Semantic-generated lemmas sharing a core namespace retain their semantic ownership and measured axioms."}
''', 1)
after = ast.parse(source)
old_functions = {n.name: n for n in before.body if isinstance(n, ast.FunctionDef)}
new_functions = {n.name: n for n in after.body if isinstance(n, ast.FunctionDef)}
assert new_functions.keys() - old_functions.keys() == {'native_geometry_specs', 'native_geometry_audit'}
assert not old_functions.keys() - new_functions.keys()
for name, node in old_functions.items():
    if name not in {'audit', 'geometric_construction_audit'}:
        assert ast.dump(node) == ast.dump(new_functions[name]), name
output = D / ('check_concise.py' if args.sealed else 'check_concise.unsealed.py')
output.write_text(source)
# The standalone foundation program changes only its ordered module inventory.
foundation = (D / 'baseline/check_foundation_core.py').read_text()
tree = ast.parse(foundation)
module_node = next(n for n in tree.body if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name) and n.targets[0].id == 'MODULES')
modules = ast.literal_eval(module_node.value) + core_modules
lines = foundation.splitlines(keepends=True)
lines[module_node.lineno-1:module_node.end_lineno] = ['MODULES = ' + literal(modules) + '\n']
foundation = ''.join(lines)
fnew = ast.parse(foundation)
assert [ast.dump(n) for n in tree.body if isinstance(n, ast.FunctionDef)] == [ast.dump(n) for n in fnew.body if isinstance(n, ast.FunctionDef)]
(D / 'check_foundation_core.py').write_text(foundation)
result = {'status': 'prepared-sealed-private-checker' if args.sealed else 'prepared-unsealed-private-template', 'main_applied': False,
          'checker_sha256': sha(output), 'foundation_checker_sha256': sha(D / 'check_foundation_core.py'),
          'new_functions': ['native_geometry_specs', 'native_geometry_audit'],
          'modified_old_functions': ['audit', 'geometric_construction_audit'], 'all_other_old_function_asts_preserved': True,
          'changed_old_constants': sorted(replacements), 'added_core_modules': core_modules,
          'legacy_core_prefixes_unchanged': True,
          'native_core_classification': 'Exact module-owned declarations and canonical public theorem names; semantic-owned core-namespace helpers retain their measured AX',
          'foundation_change': 'Append three modules only; every function AST unchanged',
          'global_census_maintenance': args.sealed, 'final_canonical_evidence_ready': args.sealed,
          'full_main_axiom_audit_claimed': False}
(D / ('checker-preparation.json' if args.sealed else 'template-preparation.json')).write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))

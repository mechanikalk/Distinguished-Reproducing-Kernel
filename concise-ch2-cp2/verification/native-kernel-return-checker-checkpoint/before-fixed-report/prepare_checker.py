"""Bounded155 checker assembly; unsealed candidates fail before any main I/O."""
from pathlib import Path
import argparse,ast,hashlib,json,pprint
D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
literal=lambda x:pprint.pformat(x,width=110,sort_dicts=True)
p=argparse.ArgumentParser();p.add_argument('--sealed',action='store_true');args=p.parse_args()
source=(D/'baseline/check_concise.py').read_text()
assert sha(D/'baseline/check_concise.py')=='0d9bffd4538c488395c1453a9406be78ccc2f8b60ee94fb443d75e3e08ed2b2d'
before=ast.parse(source)
assignments={n.targets[0].id:n for n in before.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name)}
core_modules=['Concise.'+n for n in ['NativeEqualityCore','NativeEqualityProblemCore','NativeKernelReturnCore','NativeKernelReturnProblemCore','NativeFrameKernelCore','NativeEqualityCodecs']]
constants={n:None for n in ['NATIVE_KERNEL_RETURN_ROUTE_SPECS','NATIVE_KERNEL_RETURN_OWNED','NATIVE_KERNEL_RETURN_SHARED_OWNED','NATIVE_KERNEL_RETURN_OWNED_GATES','NATIVE_KERNEL_RETURN_CENSUS','NATIVE_KERNEL_RETURN_IMPORTED_EVIDENCE','NATIVE_KERNEL_RETURN_SCOPE','NATIVE_KERNEL_RETURN_CORE_PUBLIC_THEOREMS','NATIVE_KERNEL_RETURN_FIXED_SUPPLIERS','NATIVE_KERNEL_RETURN_HISTORICAL_SUPPLIERS','NATIVE_KERNEL_RETURN_CONTEXT_KINDS']}
constants['NATIVE_KERNEL_RETURN_CORE_MODULES']=core_modules
replacements={}
if args.sealed:
    contract=json.loads((D/'native-kernel-return-final-contract.json').read_text())
    assert contract['status']=='sealed-canonical-contract'
    assert contract['baseline_checker_sha256']==sha(D/'baseline/check_concise.py')
    assert contract['template_sha256']==sha(D/'native-kernel-return-audit-template.pyfrag')
    for rel,h in contract['inputs_sha256'].items():assert sha(D.parent/rel)==h,rel
    constants.update({'NATIVE_KERNEL_RETURN_ROUTE_SPECS':contract['route_specs'],'NATIVE_KERNEL_RETURN_OWNED':contract['new_owned_contract'],
        'NATIVE_KERNEL_RETURN_SHARED_OWNED':contract['shared_owned_contract'],'NATIVE_KERNEL_RETURN_OWNED_GATES':contract['all_owned_route_gates'],'NATIVE_KERNEL_RETURN_CENSUS':contract['census'],
        'NATIVE_KERNEL_RETURN_IMPORTED_EVIDENCE':contract['frozen_full_imported_route_evidence'],'NATIVE_KERNEL_RETURN_SCOPE':contract['scope'],
        'NATIVE_KERNEL_RETURN_FIXED_SUPPLIERS':contract['fixed_suppliers'],'NATIVE_KERNEL_RETURN_HISTORICAL_SUPPLIERS':contract['historical_suppliers'],'NATIVE_KERNEL_RETURN_CONTEXT_KINDS':contract['context_kinds'],
        'NATIVE_KERNEL_RETURN_CORE_PUBLIC_THEOREMS':sorted(name for name,spec in contract['new_owned_contract'].items()
            if spec['module'] in core_modules and spec['kind']=='theorem' and name.startswith('Concise.'))})
    replacements={'FINAL_SOURCE_COHORT':sorted(contract['sources_sha256']),'KERNEL_PAIRING_CENSUS':contract['census'],'NATIVE_GEOMETRY_CENSUS':contract['census'],'NATIVE_DATUM_CENSUS':contract['census']}
lines=source.splitlines(keepends=True)
for name in sorted(replacements,key=lambda x:assignments[x].lineno,reverse=True):
    node=assignments[name];lines[node.lineno-1:node.end_lineno]=[name+' = '+literal(replacements[name])+'\n']
source=''.join(lines)
marker='INVENTORY = """import Concise\n';assert source.count(marker)==1
source=source.replace(marker,''.join(name+' = '+literal(value)+'\n' for name,value in constants.items())+marker,1)
marker='def geometric_construction_audit(rows):\n';assert source.count(marker)==1
source=source.replace(marker,(D/'native-kernel-return-audit-template.pyfrag').read_text()+'\n\n'+marker,1)
a=source.index(marker);b=source.index('\ndef checker_replacement_audit(',a);geometry=source[a:b]
marker='    results = {}\n';assert geometry.count(marker)==1
geometry=geometry.replace(marker,'''    # New datum-defining clauses preserve strict proof directions and explicit contexts.
    for endpoint, config in native_kernel_return_specs(by_name).items():
        if config.get("diagnostic_only", False):
            continue
        if endpoint in routes:
            raise AuditError(f"Duplicate native kernel return construction route: {endpoint}")
        routes[endpoint] = set(config["required"])
        forbidden_routes[endpoint] = config["forbidden_expanded"] - set(config.get("fixed_suppliers_expected_present", []))
'''+marker,1)
source=source[:a]+geometry+source[b:]
marker='''    result["native_datum_audit"] = native_datum_audit(
        raw_rows, result["geometric_construction_audit"], result["source_sha256"])
''';assert source.count(marker)==1
source=source.replace(marker,marker+'''    result["native_kernel_return_audit"] = native_kernel_return_audit(
        raw_rows, result["geometric_construction_audit"], result["source_sha256"])
''',1)
marker='def audit(result, log):\n';assert source.count(marker)==1
source=source.replace(marker,marker+'''    if NATIVE_KERNEL_RETURN_CORE_PUBLIC_THEOREMS is None:
        raise AuditError("Native kernel return canonical ownership contract is unsealed")
''',1)
marker='        if (name.startswith(CORE_PREFIXES) or name in NATIVE_GEOMETRY_CORE_PUBLIC_THEOREMS or name in NATIVE_DATUM_CORE_PUBLIC_THEOREMS) and axioms:\n';assert source.count(marker)==1
source=source.replace(marker,'        if (name.startswith(CORE_PREFIXES) or name in NATIVE_GEOMETRY_CORE_PUBLIC_THEOREMS or name in NATIVE_DATUM_CORE_PUBLIC_THEOREMS or name in NATIVE_KERNEL_RETURN_CORE_PUBLIC_THEOREMS) and axioms:\n',1)
marker='                    if name.startswith(CORE_PREFIXES) or name in NATIVE_GEOMETRY_CORE_PUBLIC_THEOREMS or name in NATIVE_DATUM_CORE_PUBLIC_THEOREMS}\n';assert source.count(marker)==1
source=source.replace(marker,'                    if name.startswith(CORE_PREFIXES) or name in NATIVE_GEOMETRY_CORE_PUBLIC_THEOREMS or name in NATIVE_DATUM_CORE_PUBLIC_THEOREMS or name in NATIVE_KERNEL_RETURN_CORE_PUBLIC_THEOREMS}\n',1)
marker='        if (row["module"] + "." in CORE_PREFIXES or row["module"] in NATIVE_GEOMETRY_CORE_MODULES or row["module"] in NATIVE_DATUM_CORE_MODULES) and row["axioms"]:\n';assert source.count(marker)==1
source=source.replace(marker,'        if (row["module"] + "." in CORE_PREFIXES or row["module"] in NATIVE_GEOMETRY_CORE_MODULES or row["module"] in NATIVE_DATUM_CORE_MODULES or row["module"] in NATIVE_KERNEL_RETURN_CORE_MODULES) and row["axioms"]:\n',1)
marker='    result["scope"] = "Every compiled theorem under namespace Concise; fresh axiom queries"\n';assert source.count(marker)==1
source=source.replace(marker,'''    result["native_kernel_return_core_public_ownership"] = {
        "modules": NATIVE_KERNEL_RETURN_CORE_MODULES,
        "public_theorem_count": len(NATIVE_KERNEL_RETURN_CORE_PUBLIC_THEOREMS),
        "scope": "Exact canonical module ownership; generated equation lemmas owned by semantic modules retain their measured axioms even when they share a core namespace."}
'''+marker,1)
after=ast.parse(source)
old_functions={n.name:n for n in before.body if isinstance(n,ast.FunctionDef)};new_functions={n.name:n for n in after.body if isinstance(n,ast.FunctionDef)}
assert new_functions.keys()-old_functions.keys()=={'native_kernel_return_specs','native_kernel_return_audit'}
assert not old_functions.keys()-new_functions.keys()
for name,node in old_functions.items():
    if name not in {'audit','geometric_construction_audit'}:assert ast.dump(node)==ast.dump(new_functions[name]),name
output=D/('check_concise.py' if args.sealed else 'check_concise.unsealed.py');output.write_text(source)
foundation=(D/'baseline/check_foundation_core.py').read_text();tree=ast.parse(foundation)
node=next(n for n in tree.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='MODULES')
modules=ast.literal_eval(node.value)+core_modules;assert len(modules)==24
lines=foundation.splitlines(keepends=True);lines[node.lineno-1:node.end_lineno]=['MODULES = '+literal(modules)+'\n'];foundation=''.join(lines)
fnew=ast.parse(foundation)
assert [ast.dump(n) for n in tree.body if isinstance(n,ast.FunctionDef)]==[ast.dump(n) for n in fnew.body if isinstance(n,ast.FunctionDef)]
(D/'check_foundation_core.py').write_text(foundation)
result={'status':'prepared-sealed-private-checker' if args.sealed else 'prepared-unsealed-private-template','main_applied':False,
 'checker_sha256':sha(output),'foundation_checker_sha256':sha(D/'check_foundation_core.py'),'new_functions':['native_kernel_return_specs','native_kernel_return_audit'],
 'modified_old_functions':['audit','geometric_construction_audit'],'all_other_old_function_asts_preserved':True,'changed_old_constants':sorted(replacements),
 'added_core_modules':core_modules,'legacy_core_prefixes_and_native_geometry_ownership_unchanged':True,'foundation_change':'Append exactly six modules; every function AST unchanged',
 'global_census_maintenance':args.sealed,'final_canonical_evidence_ready':args.sealed,'full_main_axiom_audit_claimed':False}
(D/('checker-preparation.json' if args.sealed else 'template-preparation.json')).write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))

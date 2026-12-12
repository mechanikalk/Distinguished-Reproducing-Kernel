"""Bounded private166 checker extension; baseline predicates are retained."""
from pathlib import Path
import ast,argparse,hashlib,json,pprint
D=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();lit=lambda x:pprint.pformat(x,width=110,sort_dicts=True)
p=argparse.ArgumentParser();p.add_argument('--sealed',action='store_true');args=p.parse_args()
base=json.loads((D/'baseline/manifest.json').read_text())
source=(D/'baseline/check_concise.py').read_text();assert sha(D/'baseline/check_concise.py')==base['files']['check_concise.py']=='106d934ab965d25b713c7ecf4b48c65be641ae67ec7a9628e54af71cdad82a3f'
before=ast.parse(source);assignments={n.targets[0].id:n for n in before.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name)}
core=['Concise.'+n for n in ['NativeAdjointKernelCore','NativeFiniteSumCore','NativeExpansionCore','NativeFiniteSumCodecs']]
fields=['ROUTE_SPECS','OWNED','SHARED_OWNED','OWNED_GATES','CENSUS','IMPORTED_EVIDENCE','SCOPE','CORE_PUBLIC_THEOREMS','FIXED_SUPPLIERS','HISTORICAL_SUPPLIERS','CONTEXT_KINDS']
constants={'NATIVE_FINITE_EXPANSION_'+n:None for n in fields};constants['NATIVE_FINITE_EXPANSION_CORE_MODULES']=core;replacements={}
if args.sealed:
 c=json.loads((D/'native-finite-expansion-final-contract.json').read_text());assert c['status']=='sealed-canonical-contract' and c['baseline_checker_sha256']==sha(D/'baseline/check_concise.py') and c['template_sha256']==sha(D/'native-finite-expansion-audit-template.pyfrag')
 for rel,h in c['inputs_sha256'].items():assert sha(D.parent/rel)==h,rel
 fields={'ROUTE_SPECS':'route_specs','OWNED':'new_owned_contract','SHARED_OWNED':'shared_owned_contract','OWNED_GATES':'all_owned_route_gates','CENSUS':'census','IMPORTED_EVIDENCE':'frozen_full_imported_route_evidence','SCOPE':'scope','FIXED_SUPPLIERS':'fixed_suppliers','HISTORICAL_SUPPLIERS':'historical_suppliers','CONTEXT_KINDS':'context_kinds'}
 constants.update({'NATIVE_FINITE_EXPANSION_'+k:c[v] for k,v in fields.items()})
 constants['NATIVE_FINITE_EXPANSION_CORE_PUBLIC_THEOREMS']=sorted(n for n,v in c['new_owned_contract'].items() if v['module'] in core and v['kind']=='theorem' and n.startswith('Concise.'))
 replacements={k:c['census'] for k in ['KERNEL_PAIRING_CENSUS','NATIVE_GEOMETRY_CENSUS','NATIVE_DATUM_CENSUS','NATIVE_KERNEL_RETURN_CENSUS']};replacements['FINAL_SOURCE_COHORT']=sorted(c['sources_sha256'])
lines=source.splitlines(keepends=True)
for name in sorted(replacements,key=lambda x:assignments[x].lineno,reverse=True):
 n=assignments[name];lines[n.lineno-1:n.end_lineno]=[name+' = '+lit(replacements[name])+'\n']
source=''.join(lines)
def once(a,b):
 global source
 assert source.count(a)==1,(a,source.count(a));source=source.replace(a,b,1)
marker='INVENTORY = """import Concise\n';once(marker,''.join(k+' = '+lit(v)+'\n' for k,v in constants.items())+marker)
marker='def geometric_construction_audit(rows):\n';once(marker,(D/'native-finite-expansion-audit-template.pyfrag').read_text()+'\n\n'+marker)
a=source.index(marker);b=source.index('\ndef checker_replacement_audit(',a);geom=source[a:b];mark='    results = {}\n';assert geom.count(mark)==1
geom=geom.replace(mark,'''    # New finite-expansion routes retain exact source contexts and fixed-proof policy.
    for endpoint, config in native_finite_expansion_specs(by_name).items():
        if config.get("diagnostic_only", False):
            continue
        if endpoint in routes:
            raise AuditError(f"Duplicate native finite expansion construction route: {endpoint}")
        routes[endpoint] = set(config["required"])
        forbidden_routes[endpoint] = config["forbidden_expanded"] - set(config.get("fixed_suppliers_expected_present", []))
'''+mark,1);source=source[:a]+geom+source[b:]
mark='''    result["native_kernel_return_audit"] = native_kernel_return_audit(
        raw_rows, result["geometric_construction_audit"], result["source_sha256"])
''';once(mark,mark+'''    result["native_finite_expansion_audit"] = native_finite_expansion_audit(
        raw_rows, result["geometric_construction_audit"], result["source_sha256"])
''')
mark='def audit(result, log):\n';once(mark,mark+'''    if NATIVE_FINITE_EXPANSION_CORE_PUBLIC_THEOREMS is None:
        raise AuditError("Native finite expansion canonical ownership contract is unsealed")
''')
for a,b in [
(' or name in NATIVE_KERNEL_RETURN_CORE_PUBLIC_THEOREMS) and axioms:', ' or name in NATIVE_KERNEL_RETURN_CORE_PUBLIC_THEOREMS or name in NATIVE_FINITE_EXPANSION_CORE_PUBLIC_THEOREMS) and axioms:'),
(' or name in NATIVE_KERNEL_RETURN_CORE_PUBLIC_THEOREMS}', ' or name in NATIVE_KERNEL_RETURN_CORE_PUBLIC_THEOREMS or name in NATIVE_FINITE_EXPANSION_CORE_PUBLIC_THEOREMS}'),
(' or row["module"] in NATIVE_KERNEL_RETURN_CORE_MODULES) and row["axioms"]:', ' or row["module"] in NATIVE_KERNEL_RETURN_CORE_MODULES or row["module"] in NATIVE_FINITE_EXPANSION_CORE_MODULES) and row["axioms"]:')]:once(a,b)
mark='    result["scope"] = "Every compiled theorem under namespace Concise; fresh axiom queries"\n';once(mark,'''    result["native_finite_expansion_core_public_ownership"] = {
        "modules": NATIVE_FINITE_EXPANSION_CORE_MODULES,
        "public_theorem_count": len(NATIVE_FINITE_EXPANSION_CORE_PUBLIC_THEOREMS),
        "scope": "Exact canonical core-module ownership; generated semantic helpers retain their actual owner and measured axiom set."}
'''+mark)
after=ast.parse(source);oldf={n.name:n for n in before.body if isinstance(n,ast.FunctionDef)};newf={n.name:n for n in after.body if isinstance(n,ast.FunctionDef)}
assert newf.keys()-oldf.keys()=={'native_finite_expansion_specs','native_finite_expansion_audit'} and not oldf.keys()-newf.keys()
for n,v in oldf.items():
 if n not in {'audit','geometric_construction_audit'}:assert ast.dump(v)==ast.dump(newf[n]),n
out=D/('check_concise.py' if args.sealed else 'check_concise.unsealed.py');out.write_text(source)
f=(D/'baseline/check_foundation_core.py').read_text();tree=ast.parse(f);n=next(n for n in tree.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='MODULES');modules=ast.literal_eval(n.value)+core;assert len(modules)==28 and len(set(modules))==28
lines=f.splitlines(keepends=True);lines[n.lineno-1:n.end_lineno]=['MODULES = '+lit(modules)+'\n'];f=''.join(lines);assert [ast.dump(n) for n in tree.body if isinstance(n,ast.FunctionDef)]==[ast.dump(n) for n in ast.parse(f).body if isinstance(n,ast.FunctionDef)];(D/'check_foundation_core.py').write_text(f)
r={'status':'prepared-sealed166-checker' if args.sealed else 'prepared-unsealed166-template','checker_sha256':sha(out),'foundation_checker_sha256':sha(D/'check_foundation_core.py'),'new_functions':['native_finite_expansion_specs','native_finite_expansion_audit'],'modified_old_functions':['audit','geometric_construction_audit'],'all_other_old_function_asts_preserved':True,'changed_old_constants':sorted(replacements),'added_core_modules':core,'foundation_change':'Exactly four appended modules; every old function AST unchanged.','main_applied':False,'full_main_axiom_audit_claimed':False}
(D/('checker-preparation.json' if args.sealed else 'template-preparation.json')).write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))

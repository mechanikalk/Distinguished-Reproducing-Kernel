"""Prepare additive owned/dependency gates without changing inherited gates."""
from pathlib import Path
import ast
import hashlib
import json
import pprint

R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
B=Path('/private/tmp/CH2BisectorFrameBaseline')
Q=Path(__file__).parent
BASE_SHA='7ace3971a89606efd26361b4ecde818291a9f73f9f82d888fef0952b142aff3b'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())

TEMPLATE='''
def scope_frame_bisector_specs(by_name):
    """Local contracts; full imported routes remain in the preserved private audits."""
    specs = @@SPECS@@
    for spec in specs.values():
        spec["forbidden_expanded"] = set(spec["forbidden"]) | {
            name for name in by_name
            if any(name.startswith(p) for p in spec["forbidden_prefixes"]) or
               any(p in name for p in spec["forbidden_name_fragments"])}
    return specs


def scope_frame_bisector_audit(rows, construction):
    """Exact ownership, axiom and type/body-route checks for all new modules."""
    by_name = {row["name"]: row for row in rows}
    if len(by_name) != len(rows):
        raise AuditError("Duplicate declarations in scope/frame/bisector input")
    expected_modules = @@OWNED@@
    owned_reports = {}
    for module, expected in expected_modules.items():
        owned = {row["name"]: row for row in rows if row["module"] == module}
        if owned.keys() != expected.keys():
            raise AuditError(f"Scope/frame/bisector ownership differs: {module}")
        for name, row in owned.items():
            if (not row["axioms_audited"] or row["kind"] != expected[name]["kind"] or
                    sorted(row["axioms"]) != expected[name]["axioms"]):
                raise AuditError(f"Scope/frame/bisector declaration differs: {name}")
        owned_reports[module] = {
            "declaration_count": len(owned),
            "theorem_count": sum(row["kind"] == "theorem" for row in owned.values()),
            "axiom_union": sorted({a for row in owned.values() for a in row["axioms"]}),
            "declarations": expected,
        }
    closure_cache = {}
    def closure(root):
        if root in closure_cache:
            return closure_cache[root]
        reached, pending = set(), [root]
        while pending:
            name = pending.pop()
            if name in reached:
                continue
            if name not in by_name:
                raise AuditError(f"Missing scope/frame/bisector dependency: {name}")
            reached.add(name)
            pending.extend(by_name[name]["type_references"])
            pending.extend(by_name[name]["body_references"])
        closure_cache[root] = reached
        return reached
    scope_gates = @@GATES@@
    core = expected_modules["Concise.ConstructiveScope"]
    if set(core) != set(scope_gates["empty_owned_declarations"]) or any(v["axioms"] for v in core.values()):
        raise AuditError("Constructive scope empty-owned census differs")
    for name in scope_gates["source_executables"]:
        if name not in core or core[name]["kind"] != "definition":
            raise AuditError(f"Missing constructive scope executable: {name}")
    all_forbidden = {n for n in scope_gates["all_owned_forbidden"] if n.startswith(("Concise.", "Drk."))}
    core_forbidden = {n for n in scope_gates["core_additional_forbidden"] if n.startswith(("Concise.", "Drk."))}
    scope_names = set(core) | set(expected_modules["Concise.ConstructiveScopeBridge"])
    for name in scope_names:
        forbidden = all_forbidden | (core_forbidden if name in core else set())
        if forbidden & closure(name):
            raise AuditError(f"Inherited implementation in constructive scope declaration: {name}")
    specs = scope_frame_bisector_specs(by_name)
    counts = Counter(spec["group"] for spec in specs.values())
    if counts != {"constructive_scope": 6, "frame_extension": 7, "bisector_descent": 5}:
        raise AuditError("Scope/frame/bisector route partition differs")
    selected = {}
    for root, spec in specs.items():
        row = by_name.get(root)
        if row is None or not row["axioms_audited"]:
            raise AuditError(f"Missing audited scope/frame/bisector endpoint: {root}")
        required, forbidden = set(spec["required"]), spec["forbidden_expanded"]
        unknown = ({root} | required | forbidden) - by_name.keys()
        if unknown:
            raise AuditError(f"Unknown scope/frame/bisector route names: {sorted(unknown)}")
        reached = closure(root)
        if required - reached or forbidden & reached:
            raise AuditError(f"Wrong scope/frame/bisector route {root}: "
                             f"missing={sorted(required-reached)}, forbidden={sorted(forbidden & reached)}")
        result = {"local_dependency_count": len(reached),
                  "required_present": sorted(required), "forbidden_absent": sorted(forbidden)}
        if spec["group"] != "constructive_scope" and construction["routes"].get(root) != result:
            raise AuditError(f"Construction route not independently reconciled: {root}")
        selected[root] = dict(result, group=spec["group"], kind=row["kind"], axioms=row["axioms"])
    return {"owned_modules": owned_reports, "routes": selected,
            "route_counts": dict(counts),
            "constructive_scope_owned_exclusions": {"declarations_checked": len(scope_names),
                "empty_owned_declarations": len(core), "source_executables": scope_gates["source_executables"],
                "all_owned_forbidden_local": sorted(all_forbidden), "core_forbidden_local": sorted(core_forbidden)},
            "scope": "Constructive scope retains the complete original syntax and recognizer; legacy bridges keep measured axioms. Explicit frame extension derives the map for transverse vector-calibrated completions, retaining recursive validity. Bisectors descend on the exact nonnull-focus domain including isotropic test rays. Scalar/module and whole geometric internal-certification obligations remain open."}


'''

def main():
    pins=read(Q/'checker-inputs.json')
    assert pins['ready'] is True
    assert sha(B/'scripts/check_concise.py') == sha(R/'scripts/check_concise.py') == BASE_SHA
    for path,h in pins['files'].items():
        assert sha(Path(path)) == h, path
    owned,specs,external={},{},{}
    for package in pins['packages']:
        contract=read(Path(package['owned_contract']))
        assert not set(owned)&set(contract)
        owned.update(contract)
        for entry in read(Path(package['routes'])):
            root=entry['root']; assert root not in specs
            assert all(k in entry for k in ['required','forbidden','forbidden_prefixes','forbidden_name_fragments'])
            specs[root]={ 'group':package['group'],
                **{k:sorted(n for n in entry[k] if n.startswith(('Concise.','Drk.'))) for k in ['required','forbidden']},
                **{k:entry[k] for k in ['forbidden_prefixes','forbidden_name_fragments']}}
            external[root]={k:sorted(n for n in entry[k] if not n.startswith(('Concise.','Drk.'))) for k in ['required','forbidden']}
    assert {k:len(v) for k,v in owned.items()} == pins['expected_owned_counts']
    assert len(owned)==4 and len(specs)==18
    source=(B/'scripts/check_concise.py').read_text()
    tree=ast.parse(source)
    fn=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='geometric_construction_audit')
    node=next(n for n in fn.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='results' for t in n.targets))
    insertion='''    # Derived maps and exact projective bisector descent.
    for endpoint, config in scope_frame_bisector_specs(by_name).items():
        if config["group"] == "constructive_scope":
            continue
        if endpoint in routes:
            raise AuditError(f"Duplicate scope/frame/bisector construction route: {endpoint}")
        routes[endpoint] = set(config["required"])
        forbidden_routes[endpoint] = config["forbidden_expanded"]
'''
    lines=source.splitlines(keepends=True)
    source=''.join(lines[:node.lineno-1])+insertion+''.join(lines[node.lineno-1:])
    gates=read(Path(pins['scope_strengthened_gates']))
    assert gates['empty_owned_modules']==['Concise.ConstructiveScope']
    assert len(gates['empty_owned_declarations'])==35 and len(gates['source_executables'])==7
    template=TEMPLATE.replace('@@SPECS@@',pprint.pformat(specs,sort_dicts=True,width=105)).replace('@@OWNED@@',pprint.pformat(owned,sort_dicts=True,width=105))
    template=template.replace('@@GATES@@',pprint.pformat(gates,sort_dicts=True,width=105))
    anchor='def geometric_construction_audit(rows):\n'
    assert source.count(anchor)==1
    source=source.replace(anchor,template+anchor)
    anchor='    result["domain_frame_audit"] = domain_frame_audit(raw_rows, result["geometric_construction_audit"])\n'
    assert source.count(anchor)==1
    source=source.replace(anchor,anchor+'    result["scope_frame_bisector_audit"] = scope_frame_bisector_audit(raw_rows, result["geometric_construction_audit"])\n')
    ast.parse(source)
    (Q/'check_concise.py').write_text(source)
    (Q/'external-route-contracts.json').write_text(json.dumps(external,indent=2)+'\n')
    (Q/'expected-owned-contract.json').write_text(json.dumps(owned,indent=2)+'\n')
    print(json.dumps({'checker_sha256':sha(Q/'check_concise.py'),'new_routes':len(specs),
        'new_owned_declarations':sum(map(len,owned.values())),'old_contracts_unchanged':True},indent=2))

if __name__=='__main__':
    main()

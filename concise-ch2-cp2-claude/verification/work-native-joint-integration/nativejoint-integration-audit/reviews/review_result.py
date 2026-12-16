"""Independent read-only replay of one terminal main-library audit.

Writes only a new review beside this helper. Does not import the audit runner or
verifier and never invokes Lean, Lake, installation, or a collection process.
"""
from pathlib import Path
from collections import Counter, defaultdict
import hashlib, json, re, sys

A = Path(__file__).resolve().parents[1]
I = A.parent
R = I.parents[1]
L = Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')

def digest(p):
    h = hashlib.sha256()
    with Path(p).open('rb') as f:
        for block in iter(lambda: f.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()

def read(p):
    return json.loads(Path(p).read_text())

def pins(rows):
    for path, expected in rows.items():
        assert digest(path) == expected, ('changed pin', path)
    return len(rows)

def inside(path, root):
    path, root = Path(path), Path(root)
    assert root.resolve() == root and path.resolve().is_relative_to(root), path

def graph(rows):
    nodes = {row['name']: row for row in rows}
    assert len(nodes) == len(rows)
    edges = {}
    for name, row in nodes.items():
        assert row['kind'] != 'missing', name
        edges[name] = set(row['dependencies']) | set(row['type_references']) | set(row['body_references'])
        assert edges[name] <= nodes.keys(), name
        assert edges[name] == set(row['dependencies']), name
    return nodes, edges

def walk(edges, seeds):
    seen, todo = set(), list(seeds)
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo.extend(edges[n])
    return seen

def shape(row):
    return (row['kind'], row['module'], *[set(row[k]) for k in
        ('dependencies', 'type_references', 'body_references')])

def sidecars(rows, imports=None):
    assert len({r['path'] for r in rows}) == len(rows)
    for row in rows:
        p = Path(row['path'])
        assert p.is_file() == row['exists'], p
        if row['exists']:
            assert digest(p) == row['sha256'], p
            if p.is_relative_to(R / '.lake/build/lib/lean'):
                inside(p, R / '.lake/build/lib/lean')
    if imports is not None:
        expected = {(r['module'], str(Path(r['artifact']).with_suffix(s)))
            for r in imports for s in ('.olean.private', '.olean.server', '.ilean', '.ir')}
        assert {(r['module'], r['path']) for r in rows} == expected
    return {'present': sum(r['exists'] for r in rows), 'absent': sum(not r['exists'] for r in rows)}

def main():
    B = Path(sys.argv[1]).resolve()
    assert B.is_relative_to(A / 'runs')
    output = Path(__file__).parent / (B.name + '-independent-result-review.json')
    assert not output.exists(), output
    # Do not start a result review until both main build and full audit succeeded.
    plan = read(A / 'plan.json')
    result, summary = read(B / 'result.json'), read(B / 'summary.json')
    main_result = read(plan['main_build_receipt'])
    assert result['status'] == summary['status'] == main_result['status'] == 'passed'
    assert result['exit_code'] == main_result['exit_code'] == 0
    assert not result['timed_out'] and not summary['provenance_mismatches']
    for flag in ('all_bound_files_unchanged', 'sidecar_hashes_and_absences_unchanged', 'import_sets_equal'):
        assert result[flag]

    prior = read(A / 'reviews/foundation-status-plan-review-v2.json')
    assert prior['status'] == 'independent-audit-plan-review-passed' and not prior['unresolved']
    counts = {'prior_review_pins': pins(prior['reviewed_files'])}
    app = read(plan['application_plan'])
    assert digest(plan['application_plan']) == plan['application_plan_sha256']
    assert digest(plan['source_manifest']) == plan['source_manifest_sha256']
    manifest = read(plan['source_manifest'])
    modules = set(plan['owned_modules'])
    assert len(modules) == plan['owned_module_count'] == 121
    counts['preparation_pins'] = pins(read(A / 'preparation-inputs.json')['files'])

    # Independently replay installation -> main Lake -> audit hash links.
    installed = read(plan['installation_receipt'])
    assert installed['status'] == 'passed'
    assert installed['approved_plan_sha256'] == plan['application_plan_sha256']
    assert installed['all_bound_files_unchanged'] and installed['preserved_existing_sources_and_checker_unchanged']
    assert installed['existing_source_replacements'] == 0 and not installed['original_written']
    expected_sources = {r['target']: r['source_sha256'] for r in app['install_sources']}
    assert len(expected_sources) == installed['installed_source_count'] == 121
    assert installed['source_files'] == main_result['source_files'] == expected_sources
    counts['installed_sources'] = pins(expected_sources)
    for p in expected_sources:
        inside(p, R / 'Joint')
    counts['preserved_sources'] = pins(installed['preserved_files'])
    counts['old_Concise_contract_pins'] = pins(app['main166_preservation']['unchanged_source_and_checker_files'])
    assert digest(R / 'lakefile.lean') == installed['lakefile_after_sha256'] == app['lake_config']['after_sha256']
    fresh = read(plan['fresh_candidate_gate'])
    assert fresh['status'] == 'fresh-project-source-build-passed' and fresh['stages'] == 230
    assert fresh['all_sources_exact_reviewed_candidate'] and fresh['no_prior_project_artifact_fallback']
    assert digest(plan['fresh_candidate_gate']) == installed['fresh_build_gate_sha256']
    counts['fresh_gate_evidence_pins'] = pins(fresh['evidence'])
    assert main_result['installation_receipt_sha256'] == digest(plan['installation_receipt'])
    assert Path(main_result['installation_receipt']) == Path(plan['installation_receipt'])
    assert main_result['owned_module_count'] == 121 and main_result['all_owned_artifacts_resolve_in_main_copy']
    assert main_result['preserved_sources_posthash_equal'] and main_result['all_bound_files_unchanged']
    assert Path(main_result['cwd']) == R
    assert main_result['command'][0] == str(L / 'bin/lake')
    assert main_result['command'][-2:] == ['build', 'NativeJoint']
    assert main_result['lean'] == plan['compiler'] and main_result['lean_sha256'] == digest(plan['compiler'])
    assert main_result['lake_sha256'] == digest(L / 'bin/lake')
    main_dir = Path(plan['main_build_receipt']).parent
    assert main_result['inputs_sha256'] == digest(main_dir / 'inputs.json')
    main_inputs = read(main_dir / 'inputs.json')
    counts['main_build_input_pins'] = pins(main_inputs['files'])
    assert main_inputs['command'] == main_result['command'] and main_inputs['source_files'] == expected_sources
    assert main_result['output_log_sha256'] == digest(main_dir / 'output.log')
    artifacts = read(main_dir / 'owned-artifacts.json')
    assert main_result['owned_artifacts_sha256'] == digest(main_dir / 'owned-artifacts.json')
    assert artifacts == main_result['owned_artifacts'] and {r['module'] for r in artifacts} == modules
    for row in artifacts:
        path = R / '.lake/build/lib/lean' / (row['module'] + '.olean')
        assert row['artifact'] == str(path) and digest(path) == row['artifact_sha256']
        assert row['source'] == str(R / 'Joint' / (row['module'] + '.lean'))
        assert row['source_sha256'] == expected_sources[row['source']]
        inside(path, R / '.lake/build/lib/lean')
    main_sides = read(main_dir / 'import-sidecars.json')
    assert main_sides == main_result['import_sidecars'] and main_result['import_sidecars_sha256'] == digest(main_dir / 'import-sidecars.json')
    sidecars(main_sides, artifacts)

    inputs = read(B / 'inputs.json')
    assert result['inputs_sha256'] == summary['audit_inputs_sha256'] == digest(B / 'inputs.json')
    assert summary['audit_result_sha256'] == digest(B / 'result.json')
    assert result['output_log_sha256'] == digest(B / 'output.log')
    assert inputs['command'] == [plan['compiler'], '-DwarningAsError=true', '-s', '262144', str(A / 'Audit.lean')]
    assert inputs['cwd'] == str(R) and inputs['main_build_receipt'] == plan['main_build_receipt']
    counts['audit_input_pins'] = pins(inputs['files'])
    conditions = inputs['main_build_sidecar_conditions']
    assert conditions['absent_sidecars'] == main_inputs.get('absent_sidecars', [])
    assert conditions['import_sidecars'] == main_inputs.get('import_sidecars', [])
    for p in conditions['absent_sidecars']:
        assert not Path(p).exists(), p
    sidecars(conditions['import_sidecars'])
    assert set(main_inputs['files']) <= inputs['files'].keys()

    roots = []
    for raw in inputs['LEAN_PATH'].split(':'):
        assert raw
        p = Path(raw)
        p = (R / p if not p.is_absolute() else p).resolve()
        assert p == R / '.lake/build/lib/lean' or p == L / 'lib/lean' or (p.is_relative_to(R / '.lake/packages') and str(p).endswith('/.lake/build/lib/lean'))
        roots.append(p)
    assert len(set(roots)) == len(roots) and R / '.lake/build/lib/lean' in roots
    if L / 'lib/lean' not in roots:
        roots.append(L / 'lib/lean')
    imports = read(B / 'resolved-imports.json')
    import_names = read(B / 'imported-modules.json')
    assert set(import_names) == set(read(B / 'probe-imports.json')) == {r['module'] for r in imports}
    assert len(imports) == len(import_names) == len(set(import_names))
    assert modules <= set(import_names)
    source_exceptions = []
    for row in imports:
        name = row['module']
        rel = Path(*name.split('.')).with_suffix('.olean')
        actual = next(root / rel for root in roots if (root / rel).is_file())
        assert str(actual) == row['artifact'] and digest(actual) == row['artifact_sha256'] == inputs['files'][str(actual)]
        project = name in manifest['modules'] or name in modules or name.startswith(('Concise.', 'Drk.'))
        assert row['project_module'] == project
        if project:
            assert actual == R / '.lake/build/lib/lean' / rel
            inside(actual, R / '.lake/build/lib/lean')
            source = R / 'Joint' / (name + '.lean') if name in modules else R / rel.with_suffix('.lean')
            assert row['source'] == str(source)
            inside(source, R / 'Joint' if name in modules else R / name.split('.')[0])
        if 'source' in row:
            assert digest(row['source']) == row['source_sha256'] == inputs['files'][row['source']]
        else:
            source_exceptions.append(name)
        if name in manifest['modules']:
            assert row['source_sha256'] == manifest['modules'][name]['source_sha256']
    side_counts = sidecars(read(B / 'import-sidecars.json'), imports)
    assert len(read(B / 'import-sidecars.json')) == len(imports) * 4

    # Independently traverse installed raw imports, rather than trusting label sets.
    seen, pending, external = set(), ['NativeJointRaw'], set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        source = R / 'Joint' / (name + '.lean') if name in modules else R / Path(*name.split('.')).with_suffix('.lean')
        for line in source.read_text().splitlines():
            match = re.match(r'^(?:(?:public|private)\s+)?import\s+(.+?)\s*$', line)
            if match:
                for dep in match[1].split('--', 1)[0].split():
                    if dep in manifest['modules'] or dep in modules:
                        pending.append(dep)
                    else:
                        external.add(dep)
    raw_source = read(B / 'raw-source-closure.json')
    assert seen == set(plan['raw_project_modules']) == set(raw_source['project_modules'])
    assert len(seen) == 99 and 'Init' not in seen and 'NativeJointRaw' in seen
    assert external == {'Init'} == set(raw_source['external_direct_imports'])

    nodes, edges = graph(read(B / 'full-graph.json'))
    owner_rows = read(B / 'owned-axioms.json')['rows']
    owners = {r['name']: r for r in owner_rows}
    assert len(owners) == len(owner_rows)
    assert set(owners) == set(read(B / 'compiled-inventory.json')) == {n for n, r in nodes.items() if r['module'] in modules}
    module_counts = Counter(r['module'] for r in owners.values())
    published_counts = {r['module']: r['owned_declarations'] for r in read(B / 'module-ownership.json')}
    assert set(published_counts) == modules and all(published_counts[m] == module_counts[m] for m in modules)
    assert published_counts['NativeJoint'] == published_counts['NativeJointRaw'] == 0
    reverse = defaultdict(set)
    for parent, deps in edges.items():
        for child in deps:
            reverse[child].add(parent)
    graph_axioms = {n for n, r in nodes.items() if r['kind'] == 'axiom'}
    assert graph_axioms <= set(plan['allowed_axioms'])
    affected = {ax: walk(reverse, [ax]) for ax in graph_axioms}
    independent_axes = {n: sorted(ax for ax, closure in affected.items() if n in closure) for n in owners}
    for name, row in owners.items():
        assert row['equal'] and set(independent_axes[name]) == set(row['builtin_axioms']) == set(row['memoized_axioms'])
    assert independent_axes == read(B / 'independent-owner-axioms.json')
    fingerprints = {r['name']: r for r in read(B / 'owned-expression-fingerprints.json')}
    assert set(fingerprints) == set(owners)
    raw_owners = {n for n, r in owners.items() if r['module'] in plan['raw_project_modules']}
    raw_closure = walk(edges, raw_owners)
    assert not any(nodes[n]['module'].startswith(('Mathlib', 'Drk')) for n in raw_closure)
    assert summary['raw_owned_declarations'] == len(raw_owners)
    distribution = dict(Counter(','.join(v) or '[]' for v in independent_axes.values()))
    raw_distribution = dict(Counter(','.join(independent_axes[n]) or '[]' for n in raw_owners))
    assert summary['axiom_distribution'] == distribution and summary['raw_axiom_distribution'] == raw_distribution
    assert summary['owned_declarations'] == len(owners)
    assert summary['owned_theorems'] == sum(r['kind'] == 'theorem' for r in owners.values())
    assert summary['full_graph_nodes'] == len(nodes) and summary['complete_union_edges'] == sum(map(len, edges.values()))

    provenance = read(A / 'provenance-catalog.json')
    coverage, fp_coverage, inventory_coverage = set(), set(), set()
    packages, route_names = [], []
    historical = {r['name'] for r in read(B / 'imported-drk-theorem-inventory.json')}
    assert {n for n, r in nodes.items() if r['module'].startswith('Drk.') and r['kind'] == 'theorem'} <= historical
    for package in provenance['packages']:
        assert digest(package['manifest']) == package['manifest_sha256']
        for f in package['files'].values():
            assert digest(f['path']) == f['sha256']
        files = package['files']
        old, old_edges = graph(read(files['full-graph.json']['path']))
        covered = set(owners) & old.keys()
        required = walk(old_edges, covered)
        assert required <= nodes.keys()
        for name in required:
            assert shape(nodes[name]) == shape(old[name]), (package['label'], name)
        coverage |= covered
        old_owners = {r['name']: r for r in read(files['owned-axioms.json']['path'])['rows']}
        old_modules = {old[n]['module'] for n in old_owners if n in old and old[n]['module'] in modules}
        for module in old_modules:
            assert {n for n in old_owners if old[n]['module'] == module} == {n for n in owners if nodes[n]['module'] == module}
        for name in old_owners.keys() & owners.keys():
            inventory_coverage.add(name)
            assert set(old_owners[name]['builtin_axioms']) == set(independent_axes[name])
        old_fps = {r['name']: r for r in read(files['owned-expression-fingerprints.json']['path'])}
        for name in old_fps.keys() & owners.keys():
            fp_coverage.add(name)
            for field in ('type_expr_structural_hash', 'body_expr_structural_hash', 'universe_parameters'):
                assert old_fps[name][field] == fingerprints[name][field], (name, field)
        routes = read(files['routes.json']['path']) if 'routes.json' in files else {}
        checked = []
        for name, route in routes.items():
            if name not in owners:
                continue
            closure = walk(edges, [name])
            assert closure == walk(old_edges, [name])
            for key in ('required_present', 'required', 'fixed_providers_expected_present', 'historical_suppliers_expected_present'):
                if key in route:
                    assert set(route[key]) <= closure
            for key in ('direct_body_required', 'direct_body'):
                if key in route:
                    assert set(route[key]) <= set(nodes[name]['body_references'])
            for key in ('fixed_providers_forbidden_absent', 'historical_suppliers_forbidden_absent'):
                if key in route:
                    assert not set(route[key]) & closure
            for key in ('historical_suppliers_expected_present', 'old_source_theorem_dependencies'):
                if key in route:
                    assert set(route[key]) == historical & closure
            if 'axioms' in route:
                assert set(route['axioms']) == set(independent_axes[name])
            checked.append(name)
            route_names.append((package['label'], name))
        packages.append({'label': package['label'], 'graph_covered_owners': len(covered), 'reachable_frozen_graph_rows_compared': len(required), 'inventory_modules_compared': sorted(old_modules), 'routes_checked': checked})
    assert summary['frozen_graph_covered_owners'] == len(coverage)
    assert set(summary['frozen_graph_uncovered_owners']) == set(owners) - coverage
    assert summary['frozen_inventory_and_axiom_covered_owners'] == len(inventory_coverage)
    assert summary['frozen_expression_fingerprint_covered_owners'] == len(fp_coverage)
    assert set(summary['frozen_expression_fingerprint_uncovered_owners']) == set(owners) - fp_coverage
    assert summary['frozen_routes_rechecked'] == len(route_names)
    for name, row in provenance['sources'].items():
        assert name in modules and digest(R / 'Joint' / (name + '.lean')) == row['source_sha256']
        if 'frozen_source' in row:
            assert digest(row['frozen_source']) == row['source_sha256']
            assert digest(row['frozen_artifact']) == row['frozen_artifact_sha256']
        else:
            assert row['new_import_only_umbrella'] and published_counts[name] == 0

    reviewed_paths = [A / n for n in ('plan.json', 'provenance-catalog.json', 'preparation-inputs.json', 'Audit.lean', 'Probe.lean', 'prepare.py', 'common.py', 'run.py', 'verify.py', 'README.md')]
    reviewed_paths += [B / n for n in ('result.json', 'inputs.json', 'summary.json', 'output.log', 'probe.log', 'probe-imports.json', 'imported-modules.json', 'resolved-imports.json', 'import-sidecars.json', 'raw-source-closure.json', 'full-graph.json', 'owned-axioms.json', 'compiled-inventory.json', 'owned-expression-fingerprints.json', 'module-ownership.json', 'imported-drk-theorem-inventory.json', 'independent-owner-axioms.json', 'provenance-comparison.json')]
    reviewed_paths += [Path(plan[k]) for k in ('application_plan', 'source_manifest', 'main_build_receipt', 'installation_receipt', 'fresh_candidate_gate')]
    reviewed_paths += [main_dir / n for n in ('inputs.json', 'output.log', 'owned-artifacts.json', 'import-sidecars.json')]
    reviewed_paths += [A / 'reviews/foundation-status-plan-review-v2.json', Path(__file__)]
    report = {
        'status': 'independent-integration-audit-review-passed', 'unresolved': [],
        'reviewed_files': {str(p): digest(p) for p in reviewed_paths},
        'counts': counts | {'owned_modules': len(modules), 'owned_declarations': len(owners), 'owned_theorems': summary['owned_theorems'], 'graph_nodes': len(nodes), 'union_edges': sum(map(len, edges.values())), 'actual_imports': len(imports), 'sidecars': side_counts, 'raw_owners': len(raw_owners)},
        'axiom_distribution': distribution, 'raw_axiom_distribution': raw_distribution,
        'frozen_comparison': {'baselines': len(packages), 'unique_package_manifests': len({p['manifest'] for p in provenance['packages']}), 'graph_covered_owners': len(coverage), 'inventory_and_axiom_covered_owners': len(inventory_coverage), 'fingerprint_covered_owners': len(fp_coverage), 'route_checks': len(route_names), 'packages': packages},
        'coverage_gaps': {
            'graph_by_module': dict(Counter(nodes[n]['module'] for n in set(owners) - coverage)),
            'inventory_axioms_by_module': dict(Counter(nodes[n]['module'] for n in set(owners) - inventory_coverage)),
            'fingerprints_by_module': dict(Counter(nodes[n]['module'] for n in set(owners) - fp_coverage)),
            'artifact_only_source_exceptions': source_exceptions},
        'checks': ['All current audit and main-build input pins independently rehashed.', 'Installed sources and every project primary/sidecar resolve physically inside the intended separate main-copy trees.', 'Exact 121-module ownership and complete type/body/constructor dependency union reproduced.', 'Every owned declaration builtin and memoized axiom set agrees with independently reconstructed graph closure.', 'Raw installed import closure has Init alone as an external direct source dependency; declaration closures exclude Mathlib/Drk.', 'All selected frozen graph rows, inventories, expression fingerprints, axiom sets and explicit route supplier predicates agree exactly.', 'Installation, fresh-build, main Lake and audit receipt/hash chain verified without executing any builder or collector.'],
        'scope': ['This reviews the installed initial NativeJoint library of 121 modules and 12 selected frozen baselines across 11 packages; later scalar/member/halving packages remain separate.', 'Raw quotient developments retain their measured Lean axioms; raw does not mean uniformly AX[].', 'Semantic results retain explicit ComplexInterpretation, source admission, historical suppliers and measured standard Lean axioms.', 'Frozen graph coverage and frozen-owned/fingerprint coverage are distinct; uncovered declarations still received the fresh all-owned audit.', 'Old Concise166/checker source preservation is verified through the reviewed receipt pins. Original v2 is outside the write scope and is not independently rescanned by this review.', 'This is a source/artifact/provenance integration review, not a proof of primitive foundational closure or whole-datum solution uniqueness.'],
        'lean_or_lake_executed_by_review': False, 'source_or_audit_inputs_modified': False,
    }
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'report': str(output), 'sha256': digest(output), 'counts': report['counts'], 'coverage_gaps': report['coverage_gaps']}), flush=True)

if __name__ == '__main__':
    main()

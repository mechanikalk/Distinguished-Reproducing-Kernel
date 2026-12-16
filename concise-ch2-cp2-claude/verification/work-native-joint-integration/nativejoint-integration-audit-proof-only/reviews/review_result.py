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
        if not row['exists']:
            assert not p.exists() and not p.is_symlink(), p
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
    assert result['status'] == summary['status'] == 'passed'
    assert main_result['status'] == 'direct-proof-artifact-build-passed'
    assert main_result['build_mode'] == result['build_mode'] == summary['owned_artifact_build_mode'] == 'direct-lean-olean-only'
    assert all(x[k] is False for x in (main_result, result, summary) for k in ('full_lake_build_success','native_c_requested','editor_info_requested'))
    assert result['exit_code'] == main_result['exit_code'] == 0
    assert not result['timed_out'] and not summary['provenance_mismatches']
    for flag in ('all_bound_files_unchanged', 'sidecar_hashes_and_absences_unchanged', 'import_sets_equal'):
        assert result[flag]

    prior = read(A / 'reviews/foundation-status-strict-absence-review.json')
    assert prior['status'] == 'independent-audit-plan-review-passed' and not prior['unresolved']
    counts = {'prior_review_pins': pins(prior['reviewed_files'])}
    app = read(plan['application_plan'])
    assert digest(plan['application_plan']) == plan['application_plan_sha256']
    assert digest(plan['source_manifest']) == plan['source_manifest_sha256']
    manifest = read(plan['source_manifest'])
    modules = set(plan['owned_modules'])
    assert len(modules) == plan['owned_module_count'] == 121
    counts['preparation_pins'] = pins(read(A / 'preparation-inputs.json')['files'])

    # Re-execute the independently source-reviewed read-only receipt gate, then
    # independently reconstruct every fresh stage command and publication cohort.
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(A))
    from receipt_direct import verify_direct_receipts
    gate_build, gate_roots, gate_pins, gate_conditions = verify_direct_receipts(plan, app, Path(plan['main_build_receipt']))
    assert gate_build == main_result
    counts['reviewed_receipt_gate_pins_rehashed'] = len(gate_pins)
    expected_sources = {r['target']:r['source_sha256'] for r in app['install_sources']}
    assert main_result['source_files'] == expected_sources and len(expected_sources) == 121
    counts['installed_sources'] = pins(expected_sources)
    for p in expected_sources:
        inside(p, R / 'Joint')
    installed = read(plan['installation_receipt'])
    assert installed['status'] == 'passed' and installed['source_files'] == expected_sources
    counts['preserved_sources'] = pins(installed['preserved_files'])
    counts['old_Concise_contract_pins'] = pins(app['main166_preservation']['unchanged_source_and_checker_files'])
    assert digest(R / 'lakefile.lean') == app['lake_config']['after_sha256']
    fresh = read(plan['fresh_candidate_gate'])
    assert fresh['status'] == 'fresh-project-source-build-passed' and fresh['stages'] == 230
    assert fresh['all_sources_exact_reviewed_candidate'] and fresh['no_prior_project_artifact_fallback']
    assert digest(plan['fresh_candidate_gate']) == installed['fresh_build_gate_sha256']
    counts['fresh_gate_evidence_pins'] = pins(fresh['evidence'])
    main_dir = Path(plan['main_build_receipt']).parent
    main_inputs = read(main_dir / 'inputs.json')
    counts['direct_build_input_pins'] = pins(main_inputs['files'])
    fallback = read(plan['direct_build_plan'])
    assert len(fallback['owned_modules']) == len(main_result['stages']) == 121
    assert len(fallback['baseline_modules']) == 109
    main_out = R / '.lake/build/lib/lean'
    extra_reviewed_paths = [Path(plan['direct_build_plan']), Path(plan['direct_build_runner']), Path(main_result['adoption_receipt']), Path(main_result['baseline_result']), Path(main_result['prior_lake_result']), Path(main_result['prior_direct_result'])]
    assert read(main_result['prior_lake_result'])['status'] == read(main_result['prior_direct_result'])['status'] == 'failed'
    completed, publications, fresh_locations = set(), [], []
    for index, (row, entry) in enumerate(zip(fallback['owned_modules'], main_result['stages'])):
        name = row['module']
        assert entry['module'] == name and entry['index'] == index and entry['exit_code'] == 0
        stage = main_dir / 'stages' / f'{index:03d}-{name}'
        assert entry['result'] == str(stage / 'result.json') and digest(stage / 'result.json') == entry['result_sha256']
        sr = read(stage / 'result.json')
        assert sr['status'] == 'passed' and sr['exit_code'] == 0 and sr['module'] == name
        command = [str(L / 'bin/lean'), '-DwarningAsError=true', '-R', str(R / 'Joint'), '-o', str(stage / 'fresh-output' / (name + '.olean')), row['source']]
        assert sr['command'] == command
        assert sr['full_lake_build_success'] is False and sr['native_c_requested'] is False and sr['editor_info_requested'] is False
        assert digest(row['source']) == digest(stage / (name + '.lean')) == row['source_sha256']
        assert digest(stage / 'inputs.json') == sr['inputs_sha256']
        si = read(stage / 'inputs.json')
        assert si['command'] == command and si['source_sha256'] == row['source_sha256']
        assert si['common_inputs_sha256'] == digest(main_dir / 'inputs.json')
        assert si['resolved_direct_imports'] == sr['resolved_direct_imports']
        actual_project = set()
        for dep in sr['resolved_direct_imports']:
            p = Path(dep['path'])
            assert digest(p) == dep['sha256'] and p.resolve() == p
            if p.is_relative_to(main_out):
                name_dep = '.'.join(p.relative_to(main_out).with_suffix('').parts)
                assert name_dep == dep['module']
                assert name_dep in completed or name_dep in {x['module'] for x in fallback['baseline_modules']}
                actual_project.add(name_dep)
        assert actual_project == set(row['project_dependencies'])
        expected_fresh, expected_main = [], []
        for suffix in ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir'):
            p, q = stage / 'fresh-output' / (name + suffix), main_out / (name + suffix)
            assert p.exists() == q.exists()
            for dest, path in ((expected_fresh,p),(expected_main,q)):
                assert not path.is_symlink()
                item = {'module':name,'path':str(path),'exists':path.is_file()}
                if item['exists']:
                    item['sha256'] = digest(path)
                else:
                    assert not path.exists()
                dest.append(item)
            assert expected_fresh[-1].get('sha256') == expected_main[-1].get('sha256')
            inside(q, main_out)
        assert expected_fresh[0]['exists']
        assert sr['fresh_output_locations'] == expected_fresh and sr['published_locations'] == expected_main
        assert digest(sr['output_log']) == sr['output_log_sha256']
        assert not (main_out / (name + '.trace')).exists()
        fresh_locations += expected_fresh
        publications += expected_main
        completed.add(name)
        extra_reviewed_paths += [stage / 'result.json', stage / 'inputs.json']
    assert completed == modules
    assert main_result['import_sidecars'] == [r for r in publications if not r['path'].endswith('.olean')]
    assert len(main_result['import_sidecars']) == 484
    counts['fresh_direct_compiler_successes'] = len(completed)
    counts['fresh_and_main_locations_independently_compared'] = len(publications)
    counts['owned_sidecar_present'] = sum(r['exists'] for r in main_result['import_sidecars'])
    counts['owned_sidecar_absent'] = sum(not r['exists'] for r in main_result['import_sidecars'])
    base = read(main_result['baseline_result'])
    assert base['status'] == 'passed' and base['exit_code'] == 0
    assert base['command'] == [str(L / 'bin/lake'), '--rehash', '--wfail', 'build'] + [r['module'] for r in fallback['baseline_modules']]
    assert base['dependency_artifacts'] == main_result['dependency_artifacts']
    for row in main_result['dependency_artifacts']:
        assert digest(row['source']) == row['source_sha256'] and digest(row['artifact']) == row['artifact_sha256']
        inside(row['artifact'], main_out)
    sidecars(main_result['dependency_locations'])
    counts['baseline_locations_checked'] = len(main_result['dependency_locations'])
    archive = read(main_result['archive_manifest'])
    assert len(archive) == 726
    for row in archive:
        if row['exists']:
            p = main_dir / 'prior-owned-artifacts' / Path(row['path']).relative_to(main_out)
            assert row['archive'] == str(p) and digest(p) == row['sha256'] == row['archive_sha256']
    counts['archived_prior_owned_locations_checked'] = len(archive)
    artifacts = main_result['owned_artifacts']
    inputs = read(B / 'inputs.json')
    assert result['inputs_sha256'] == summary['audit_inputs_sha256'] == digest(B / 'inputs.json')
    assert summary['audit_result_sha256'] == digest(B / 'result.json')
    assert result['output_log_sha256'] == digest(B / 'output.log')
    assert inputs['command'] == [plan['compiler'], '-DwarningAsError=true', '-s', '262144', str(A / 'Audit.lean')]
    assert inputs['cwd'] == str(R) and inputs['main_build_receipt'] == plan['main_build_receipt']
    counts['audit_input_pins'] = pins(inputs['files'])
    conditions = inputs['main_build_sidecar_conditions']
    assert conditions == gate_conditions
    assert all(inputs['files'].get(p) == h for p,h in gate_pins.items())
    for p in conditions['absent_sidecars']:
        assert not Path(p).exists() and not Path(p).is_symlink(), p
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

    reviewed_paths = [A / n for n in ('plan.json', 'provenance-catalog.json', 'preparation-inputs.json', 'Audit.lean', 'Probe.lean', 'prepare.py', 'common.py', 'receipt_direct.py', 'run.py', 'verify.py', 'README.md', 'v2-origin.json', 'v3-origin.json')]
    reviewed_paths += [B / n for n in ('result.json', 'inputs.json', 'summary.json', 'output.log', 'probe.log', 'probe-imports.json', 'imported-modules.json', 'resolved-imports.json', 'import-sidecars.json', 'raw-source-closure.json', 'full-graph.json', 'owned-axioms.json', 'compiled-inventory.json', 'owned-expression-fingerprints.json', 'module-ownership.json', 'imported-drk-theorem-inventory.json', 'independent-owner-axioms.json', 'provenance-comparison.json')]
    reviewed_paths += [Path(plan[k]) for k in ('application_plan', 'source_manifest', 'main_build_receipt', 'installation_receipt', 'fresh_candidate_gate')]
    reviewed_paths += [main_dir / n for n in ('inputs.json', 'owned-artifacts.json', 'import-sidecars.json', 'dependency-artifacts.json', 'dependency-locations.json', 'stages.json', 'prior-owned-locations.json')]
    reviewed_paths += extra_reviewed_paths
    reviewed_paths += [A / 'reviews/foundation-status-strict-absence-review.json', Path(__file__)]
    preservation_path = A / 'reviews/foundation-status-source-preservation-review.json'
    preservation = read(preservation_path)
    assert preservation['status'] == 'independent-source-preservation-review-passed' and not preservation['unresolved']
    pins(preservation['reviewed_files'])
    reviewed_paths.append(preservation_path)
    report = {
        'status': 'independent-integration-audit-review-passed', 'unresolved': [],
        'reviewed_files': {str(p): digest(p) for p in reviewed_paths},
        'counts': counts | {'owned_modules': len(modules), 'owned_declarations': len(owners), 'owned_theorems': summary['owned_theorems'], 'graph_nodes': len(nodes), 'union_edges': sum(map(len, edges.values())), 'actual_imports': len(imports), 'sidecars': side_counts, 'raw_owners': len(raw_owners)},
        'axiom_distribution': distribution, 'raw_axiom_distribution': raw_distribution,
        'independent_source_preservation': {'report': str(preservation_path), 'sha256': digest(preservation_path), 'original_snapshot_files': preservation['original_snapshot_files_compared'], 'copied_Drk_files': preservation['copied_Drk_snapshot_files_compared'], 'old_Lean_sources': preservation['main166_Lean_sources_rehashed'], 'installed_Lean_sources': preservation['installed_Joint_Lean_sources_rehashed'], 'known_metadata_differences': preservation['known_preexisting_metadata_differences']},
        'frozen_comparison': {'baselines': len(packages), 'unique_package_manifests': len({p['manifest'] for p in provenance['packages']}), 'graph_covered_owners': len(coverage), 'inventory_and_axiom_covered_owners': len(inventory_coverage), 'fingerprint_covered_owners': len(fp_coverage), 'route_checks': len(route_names), 'packages': packages},
        'coverage_gaps': {
            'graph_by_module': dict(Counter(nodes[n]['module'] for n in set(owners) - coverage)),
            'inventory_axioms_by_module': dict(Counter(nodes[n]['module'] for n in set(owners) - inventory_coverage)),
            'fingerprints_by_module': dict(Counter(nodes[n]['module'] for n in set(owners) - fp_coverage)),
            'artifact_only_source_exceptions': source_exceptions},
        'checks': ['All current audit and main-build input pins independently rehashed.', 'Installed sources and every project primary/sidecar resolve physically inside the intended separate main-copy trees.', 'Exact 121-module ownership and complete type/body/constructor dependency union reproduced.', 'Every owned declaration builtin and memoized axiom set agrees with independently reconstructed graph closure.', 'Raw installed import closure has Init alone as an external direct source dependency; declaration closures exclude Mathlib/Drk.', 'All selected frozen graph rows, inventories, expression fingerprints, axiom sets and explicit route supplier predicates agree exactly.', 'Reviewed read-only direct receipt validator replayed; all 121 compiler commands, source snapshots and fresh/main publication cohorts independently reconstructed. Installation, fresh-build, baseline109, failed prior attempts and audit receipt chain verified without invoking a builder or collector.'],
        'scope': ['This reviews the installed initial NativeJoint library of 121 modules and 12 selected frozen baselines across 11 packages; later scalar/member/halving packages remain separate.', 'Raw quotient developments retain their measured Lean axioms; raw does not mean uniformly AX[].', 'Semantic results retain explicit ComplexInterpretation, source admission, historical suppliers and measured standard Lean axioms.', 'Frozen graph coverage and frozen-owned/fingerprint coverage are distinct; uncovered declarations still received the fresh all-owned audit.', 'Old Concise166/checker source preservation is verified through the reviewed receipt pins. Original v2 is outside the write scope and is not independently rescanned by this review.', 'The 121 owned proof artifacts were built with -o only; no successful full NativeJoint Lake/C build or IDE metadata build is claimed. Both previous attempts remain unsuccessful evidence.', 'This is a source/artifact/provenance integration review, not a proof of primitive foundational closure or whole-datum solution uniqueness.'],
        'lean_or_lake_executed_by_review': False, 'source_or_audit_inputs_modified': False,
    }
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'report': str(output), 'sha256': digest(output), 'counts': report['counts'], 'coverage_gaps': report['coverage_gaps']}), flush=True)

if __name__ == '__main__':
    main()

"""Seal completed independent evidence only; never modify the main project."""
from pathlib import Path
import hashlib
import json

D = Path(__file__).resolve().parent
R = D.parents[2]
read = lambda p: json.loads(p.read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

result = read(D / 'Audit-result.json')
comparison = read(D / 'independent-comparison.json')
assert result['returncode'] == 0
assert comparison['status'] == 'passed-independent-candidate-comparison'
assert read(D / 'AuditSyntax-result.json')['returncode'] == 0
assert read(D / 'routes.json')['status'] == 'passed'
assert result['inputs_sha256'] == sha(D / 'run-inputs.json')
inputs = read(D / 'run-inputs.json')
for key in ['sources', 'artifacts', 'all_candidate_artifacts', 'baseline_sources']:
    for rel, digest in inputs['candidate'][key].items():
        assert sha(R / rel) == digest
for rel, digest in inputs['private_umbrella'].items():
    assert sha(R / rel) == digest
assert inputs['audit_source_sha256'] == sha(D / 'Audit.lean')
assert inputs['route_specs_sha256'] == sha(D / 'route-specs.json')
source = (D / 'Audit.lean').read_text()
assert source.replace('run_cmd do', 'def auditSyntaxValidation : CommandElabM Unit := do') == (D / 'AuditSyntax.lean').read_text()
peer_path = R / 'verification/work-construction-validity/semantics/checker-review/independent-audit-helper-review.json'
peer = read(peer_path)
assert peer['status'] == 'passed-static-review' and not peer['unresolved']
for rel, digest in peer['reviewed_helpers'].items():
    assert sha(R / rel) == digest
exporter_path = R / 'scripts/verification/ExportConciseDependencies.lean'
exporter = exporter_path.read_text()
memo_source = exporter[exporter.index('structure Node where'):exporter.index('def ownedModule')]
assert memo_source in source
review = read(D / 'source-scope-review.json')
review['status'] = 'passed-independent-source-and-compiled-scope-review'
review['strict_audit_result_sha256'] = sha(D / 'Audit-result.json')
review['independent_comparison_sha256'] = sha(D / 'independent-comparison.json')
review['scope_is_private_unpromoted_candidate'] = True
(D / 'source-scope-review.json').write_text(json.dumps(review, indent=2) + '\n')

owned = read(D / 'owned-axioms.json')
routes = read(D / 'routes.json')
manifest = {
    'status': 'passed-private-concise-validity-candidate-audit',
    'promotion_status': 'unpromoted; no main source, artifact, checker or ledger changes by this auditor',
    'owned_declarations': 269, 'new_owned_theorems': 16,
    'old_owned_survivors_with_exact_axiom_sets_preserved': 253,
    'retired_old_generated_declarations': 1,
    'source_signatures_checked': 192,
    'candidate_concise_owned': 4270, 'candidate_local_graph_rows': 10913,
    'full_imported_graph_nodes': owned['full_graph_nodes'],
    'full_imported_graph_edges': owned['full_graph_edges'],
    'route_count': routes['route_count'],
    'enforced_routes': routes['enforced_route_count'],
    'explicit_data_wrapper_diagnostics': routes['diagnostic_route_count'],
    'new_bridge_axioms': ['Classical.choice', 'Quot.sound', 'propext'],
    'retained_foundations': 'Existing complex scalar model, calibrated frames, Nat and Lean/Mathlib foundations; residual old arithmetic validators and fixed multiplication coefficients in preserved quotient data wrappers are explicitly recorded.',
    'evidence_policy': 'Every affected owned declaration, including private/generated, compared with builtin collectAxioms under the exact checked-kernel memo policy. Full imported type/body closure for routes. Fresh complete local graph from the actual private umbrella. Compiled raw type/universe/kind preservation bound separately; reference equality is not presented as type equality.',
    'attempts_preserved': ['private-name-literal-attempt', 'unbounded-wrapper-and-tail-attempt'],
    'independent_static_review': {'path': str(peer_path.relative_to(R)), 'sha256': sha(peer_path)},
    'memo_policy_byte_copy': {'path': str(exporter_path.relative_to(R)), 'sha256': sha(exporter_path),
                              'slice_sha256': hashlib.sha256(memo_source.encode()).hexdigest()},
    'files': {str(p.relative_to(D)): sha(p) for p in sorted(D.rglob('*'))
              if p.is_file() and p.name != 'manifest.json' and '__pycache__' not in p.parts},
    'external_evidence': comparison['evidence_sha256'],
    'source_and_artifact_bindings': inputs,
}
# Include nested attempt manifests too; only this new top-level manifest is excluded.
for p in sorted(D.rglob('manifest.json')):
    if p.parent != D:
        manifest['files'][str(p.relative_to(D))] = sha(p)
(D / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
print(json.dumps({'manifest': str(D / 'manifest.json'), 'sha256': sha(D / 'manifest.json'),
                  'frozen_file_count': len(manifest['files']), 'status': manifest['status']}, indent=2))

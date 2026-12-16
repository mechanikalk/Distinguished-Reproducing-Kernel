from pathlib import Path
import hashlib, json

D = Path(__file__).resolve().parent
R = D.parents[2]
Q = D.parent
read = lambda p: json.loads(p.read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
summary = read(D / 'review-summary.json')
assert summary['status'] == 'passed-focused-compiled-preservation'
assert read(D / 'Preservation-result.json')['returncode'] == 0
inputs = read(D / 'inputs.json')
for key in ['old_artifacts', 'new_artifacts', 'old_candidate_sources', 'new_sources']:
    for rel, digest in inputs[key].items():
        assert sha(R / rel) == digest
peer_path = Q / 'next-lower-review/scoped-private-reelaboration-review.json'
peer = read(peer_path)
assert not peer['unresolved'] and peer['status'].startswith('passed')
for rel, digest in peer['reviewed_files'].items():
    assert '/' not in rel
    assert sha(D / rel) == digest
predecessor_path = Q / 'next-lower-review/optimized-preservation-review.json'
predecessor = read(predecessor_path)
assert sha(predecessor_path) == peer['predecessor_optimized_review_sha256']
original_review_path = Q / 'next-lower-review/static-preservation-review.json'
original_review = read(original_review_path)
assert sha(original_review_path) == predecessor['predecessor_review_sha256']
assert original_review['contracts_sha256'] == sha(D / 'eager-normalization-attempt/contracts.json')
assert predecessor['preserved_eager_tail_sha256'] == sha(D / 'eager-normalization-attempt/preservation-tail.txt')
parent_path = Q / 'next-lower-validity/manifest.json'
assert sha(parent_path) == inputs['new_exploratory_manifest_sha256']
parent = read(parent_path)
assert all(sha(parent_path.parent / rel) == digest for rel, digest in parent['files'].items())
manifest = {
    'status': 'passed-focused-lower-validity-compiled-preservation',
    'compared_owned_declarations': summary['compared_owned_declarations'],
    'affected_module_names': 58,
    'old_baseline': 'Exact frozen112-source private concise-candidate compiled environment',
    'new_candidate': 'Frozen113-source next-lower-validity private compiled environment',
    'old_baseline_audit_manifest_sha256': inputs['old_baseline_audit_manifest_sha256'],
    'new_exploratory_manifest_sha256': inputs['new_exploratory_manifest_sha256'],
    'raw_types_and_universes_preserved': True,
    'intentional_proof_replacements': 6,
    'public_owner_transfers': 10,
    'private_helper_rename_and_transfer': 1,
    'generic_helper_reference_only_body_change': 1,
    'additional_nonidentical_private_helper_reelaboration': 1,
    'raw_body_equal_count': summary['raw_body_equal_count'],
    'normalized_body_equal_before_private_rename_count': summary['normalized_body_equal_before_private_rename_count'],
    'normalized_body_equal_after_private_rename_count': summary['normalized_body_equal_after_private_rename_count'],
    'focused_old_new_builtin_axiom_comparisons': 7,
    'scope_limit': 'Full compiled declaration preservation only within the58 affected module names, allowing six public proof replacements, one generic helper-name reference change, and one explicitly nonidentical private helper re-elaboration. Builtin AX compares the six public replacements and private helper. No all-owned AX sweep, global supplier-absence claim or main integration. Fixed coefficient and scalar foundations remain.',
    'independent_static_review': {'path': str(peer_path.relative_to(R)), 'sha256': sha(peer_path)},
    'predecessor_static_review': {'path': str(predecessor_path.relative_to(R)), 'sha256': sha(predecessor_path)},
    'original_static_review': {'path': str(original_review_path.relative_to(R)), 'sha256': sha(original_review_path)},
    'files': {str(p.relative_to(D)): sha(p) for p in sorted(D.rglob('*'))
              if p.is_file() and p != D / 'manifest.json' and '__pycache__' not in p.parts},
}
(D / 'manifest.json').write_text(json.dumps(manifest, indent=2)+'\n')
assert all(sha(D / rel) == digest for rel, digest in manifest['files'].items())
print(json.dumps({'path': str(D / 'manifest.json'), 'sha256': sha(D / 'manifest.json'),
                  'files': len(manifest['files']), 'status': manifest['status']}, indent=2))

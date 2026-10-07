from pathlib import Path
from zipfile import ZipFile
import datetime, hashlib, json, re

root = Path.cwd()
here = root / 'output/pdf/lean-review-guide'
logpath = root / 'tmp/optional-target-review/make-check.log'
log = logpath.read_text()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
jobs = re.findall(r'Build completed successfully \((\d+) jobs\)', log)
assert jobs == ['3085']
reports = re.findall(r'^(checks/\S+\.lean): examples passed; (\d+) theorem reports checked; axioms: (.+)\.$', log, re.M)
assert len(reports) == 24 and sum(int(n) for _, n, _ in reports) == 440
assert 'Verified 76 imported files and all three publication checksums.' in log
assert '461 monomial moments, 5 Hermitian metric determinants, and 5 pair-invariance checks.' in log
assert '9 matrices, 45 Jacobians, 225 ordered kernel pairs.' in log
checks = []
for path, n, ax in reports:
    axioms = [] if ax == 'none' else ax.split(', ')
    assert set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
    checks.append(dict(path=path, passed=True, reports=int(n), axioms=axioms,
                       sha256=sha(root/path), reused=False))
previous = json.loads((here/'proof-validation.json').read_text())
sources = {p: sha(root/p) for p in previous['source_hashes']}
annotation = re.compile(r'^-- Review(?: role| setup):[^\n]*\n', re.M)
with ZipFile(root/'tmp/optional-target-review/before.zip') as z:
    for path in sources:
        assert annotation.sub('', (root/path).read_text()).encode() == annotation.sub('', z.read(path).decode()).encode(), path
roles = json.loads((root/'docs/lean-review-roles.json').read_text())
assert roles['declaration_count'] == 581 and roles['module_count'] == 34
assert roles['source_hashes'] == {p:sources[p] for p in roles['source_hashes']}
for d in roles['declarations']:
    lines = (root/d['path']).read_text().splitlines()
    assert lines[d['label_line']-1] == f"-- Review role: {d['role']} | {d['id']}"
assert roles['compiled_export_sha256'] == sha(root/'docs/lean-review-compiled-dependencies.json')
record = dict(
    verified_at_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    command='PYTHONUNBUFFERED=1 make check', exit_code=0,
    build=dict(passed=True, jobs=3085, warnings_as_errors=True),
    audit=dict(passed=True, check_files=24, axiom_reports=440, all_checks_fresh=True, checks=checks),
    source_verification='76 imported files and all three publication checksums verified.',
    exact_arithmetic=dict(monomial_moments=461, metric_determinants=5, pair_invariance_checks=5,
                          matrices=9, jacobians=45, ordered_kernel_pairs=225),
    make_check_log=dict(path=str(logpath.relative_to(root)), sha256=sha(logpath)),
    source_hashes=sources,
    role_audit=dict(named_declarations=581, implementation_modules=34, counts=roles['counts'],
                    annotations_complete=True, source_changes_are_only_role_comment_relabels=True,
                    statements_proofs_and_original_comments_byte_identical=True,
                    compiled_export_reused_after_comment_only_comparison=True, direct_route_checked_separately=True,
                    files={p:sha(root/p) for p in ['docs/lean-review-role-spec.json',
                        'docs/lean-review-roles.json', 'docs/lean-review-roles.tsv',
                        'docs/lean-review-compiled-dependencies.json', 'docs/lean-direct-route-audit.json']}),
    scope='Relabel five interfaces as optional target bookkeeping. Clarify response retention versus boundary exhaustion and audit the direct symmetry/Euler/determinant route. No mathematical statements, proofs, or hypotheses changed; only role labels changed in active Lean source.',
    validation_origin='checks/optional-target-verification.json')
out = root/'checks/optional-target-verification.json'
out.write_text(json.dumps(record, indent=2)+'\n')
(here/'proof-validation.json').write_bytes(out.read_bytes())
(here/'axiom-audit.txt').write_text('\n'.join(line for line in log.splitlines() if line.startswith('checks/') and 'examples passed;' in line)+'\n')
print(json.dumps({'record':str(out), 'source_files':len(sources), 'checks':len(checks), 'reports':440}, indent=2))

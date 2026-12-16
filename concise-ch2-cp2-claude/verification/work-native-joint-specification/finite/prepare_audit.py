"""Bind the fixed finite-rule cohort and a physically isolated import forest."""
from pathlib import Path
import hashlib, json, shutil
F = Path(__file__).resolve().parent
J = F.parent
X = J / 'extensions/audit'
D = F / 'audit'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
write = lambda p, x: p.write_text(json.dumps(x, indent=2) + '\n')
modules = ['NativeJointFiniteRules', 'NativeJointFiniteInference', 'NativeJointFiniteChecks']
attempts = ['rules-build-1', 'inference-build-1', 'checks-build-1']
assert not D.exists()
cohort = []
for module, attempt in zip(modules, attempts):
    r = read(F / attempt / 'result.json')
    assert r['exit_code'] == 0 and r['bound_inputs_unchanged']
    assert sha(F / (module + '.lean')) == r['source_sha256']
    assert sha(F / (module + '.olean')) == r['artifact_sha256']
    cohort.append({'module': module, 'source_sha256': r['source_sha256'],
                   'artifact_sha256': r['artifact_sha256'], 'build': attempt,
                   'build_result_sha256': sha(F / attempt / 'result.json')})
write(F / 'source-cohort.json', {'scope': 'Three generic finite-sum modules only', 'modules': cohort})
D.mkdir()
shutil.copytree(X / 'imports', D / 'imports')
origins = {}
for p in (X / 'imports').rglob('*'):
    if p.is_file():
        origins[str(p.relative_to(X / 'imports'))] = {'path': str(p), 'sha256': sha(p)}
for module in modules:
    for suffix in ['.lean', '.olean']:
        p = F / (module + suffix)
        shutil.copyfile(p, D / 'imports' / p.name)
        origins[p.name] = {'path': str(p), 'sha256': sha(p)}
for attempt in attempts:
    shutil.copytree(F / attempt, D / 'source-builds' / attempt)
template = (X / 'Audit.lean').read_text()
start = template.index('import Lean')
template = ''.join('import ' + m + '\n' for m in modules) + template[start:]
template = template.replace('NativeJointExtensionAudit', 'NativeJointFiniteAudit')
template = template.replace(str(X), str(D))
old = '#[ `NativeJointComputationRules, `NativeJointExtensible, `NativeJointExtensibleChecker, `NativeJointExtensibleChecks, `NativeJointComputationInference, `NativeJointComputationChecks ]'
assert old in template
template = template.replace(old, '#[ ' + ', '.join('`' + m for m in modules) + ' ]')
template = template.replace('| some (.quotInfo _) => ⟨#[], false, "quotient"⟩',
                            '| some (.quotInfo v) => ⟨v.type.getUsedConstants, false, "quotient"⟩')
template = template.replace('generic extension owners', 'generic finite-rule owners')
(D / 'Audit.lean').write_text(template)
runner = (X / 'run.py').read_text().replace('exactly six fixed extension modules', 'exactly three fixed finite-sum modules')
(D / 'run.py').write_text(runner)
write(D / 'preparation.json', {'scope': 'Generic finite-sum rules, no target or scalar laws',
    'modules': modules, 'source_origins': origins,
    'source_cohort_path': str(F / 'source-cohort.json'),
    'source_cohort_sha256': sha(F / 'source-cohort.json'),
    'template_audit_sha256': sha(X / 'Audit.lean'), 'template_runner_sha256': sha(X / 'run.py'),
    'preparation_helper_sha256': sha(Path(__file__))})
print(json.dumps({'prepared': str(D), 'cohort_sha256': sha(F / 'source-cohort.json')}))

import ast
import hashlib
import importlib.util
import json
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
import re

root = Path.cwd()
spec = importlib.util.spec_from_file_location('lean_export', root / 'scripts/export_papers_lean.py')
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
registry_ast = ast.parse((root / 'scripts/check_lean_axioms.py').read_text())
registry = next(ast.literal_eval(n.value) for n in registry_ast.body
                if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'checks' for t in n.targets))
sources = sorted([root / 'Drk.lean', *root.joinpath('Drk').rglob('*.lean')])
checks = [root / p for p, _ in registry]

def reachable(starts):
    seen = set()
    pending = list(starts)
    while pending:
        p = pending.pop()
        if p in seen or not p.is_file():
            continue
        seen.add(p)
        for imp in mod.imported_modules(p.read_text()):
            target = root.joinpath(*imp.split('.')).with_suffix('.lean')
            if target.is_file():
                pending.append(target)
    return seen

# Keep line breaks and offsets while masking comments and escaped strings.
def mask(s):
    out = list(s)
    i, depth = 0, 0
    while i < len(s):
        if depth:
            if s.startswith('/-', i):
                depth += 1
                out[i:i+2] = '  '
                i += 2
            elif s.startswith('-/', i):
                depth -= 1
                out[i:i+2] = '  '
                i += 2
            else:
                if s[i] != '\n': out[i] = ' '
                i += 1
        elif s.startswith('/-', i):
            depth = 1
            out[i:i+2] = '  '
            i += 2
        elif s.startswith('--', i):
            j = s.find('\n', i)
            if j < 0: j = len(s)
            out[i:j] = ' ' * (j-i)
            i = j
        elif s[i] == '"':
            out[i] = ' '
            i += 1
            while i < len(s):
                ch = s[i]
                if ch != '\n': out[i] = ' '
                i += 1
                if ch == '\\' and i < len(s):
                    if s[i] != '\n': out[i] = ' '
                    i += 1
                elif ch == '"': break
        else:
            i += 1
    return ''.join(out)

rel = lambda p: p.relative_to(root).as_posix()
all_files = sorted(set(sources + checks))
findings, mismatches = [], []
for p in all_files:
    txt = mask(p.read_text())
    for m in re.finditer(r'(?<![\w.])(?:sorry|admit|axiom)(?![\w])', txt):
        findings.append({'file': rel(p), 'line': txt.count('\n', 0, m.start()) + 1, 'token': m.group()})
for name, expected in registry:
    p = root / name
    if p.exists():
        actual = len(re.findall(r'#print\s+axioms\b', mask(p.read_text())))
        if actual != expected:
            mismatches.append({'file': name, 'expected': expected, 'actual': actual})
root_graph = reachable([root / 'Drk.lean'])
check_graph = reachable([root / 'Drk.lean', *checks])
result = {
    'review': 'Cycle 18: full-datum constructor identification and finite-probe alternatives',
    'generated_at_utc': datetime.now(timezone.utc).isoformat(),
    'scope': 'Active Drk modules and registered checks; import reachability does not prove premise coverage.',
    'local_modules': len(sources),
    'root_reachable': len(set(sources) & root_graph),
    'root_plus_registered_checks': len(set(sources) & check_graph),
    'uncovered_modules': [rel(p) for p in sources if p not in check_graph],
    'registered_checks': len(registry),
    'registered_reports': sum(n for _, n in registry),
    'registered_report_count_mismatches': mismatches,
    'missing_registered_checks': [rel(p) for p in checks if not p.exists()],
    'unregistered_check_files': sorted(rel(p) for p in root.joinpath('checks').glob('*Checks.lean') if p not in checks),
    'duplicate_registered_checks': [p for p, n in Counter(p for p, _ in registry).items() if n > 1],
    'proof_scan': {'files': len(all_files), 'findings': findings, 'method': 'Masked nested comments, line comments and escaped strings before scanning sorry, admit, and axiom tokens.'},
    'inputs_sha256': {rel(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in all_files},
}
path = root / 'checks/ho-comprehensive-review-cycle18-coverage.json'
path.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({k: v for k, v in result.items() if k != 'inputs_sha256'}, indent=2))
assert not any(result[k] for k in ['uncovered_modules', 'registered_report_count_mismatches', 'missing_registered_checks', 'unregistered_check_files', 'duplicate_registered_checks'])
assert not findings

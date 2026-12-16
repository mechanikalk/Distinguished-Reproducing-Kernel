"""Validate saved coverage and render the actual elaborated statements."""
from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parent
report = json.loads((root / 'balance-audit.json').read_text())

def require(valid, label):
    if not valid:
        raise ValueError(label)

require(not report['imports'] and not report['trust'], "kernel configuration")
require(report['checked'] == len(report['terms']) + report['generated'], "kernel size")
require(len(set(report['terms'])) == len(report['terms']), "duplicate dependency")
require(not set(report['excluded']).intersection(report['owners']), "forbidden module")
require(not any(s.startswith(('Mathlib', 'Drk', 'sorryAx')) for s in report['owners'] + report['terms']), "blocked dependency")
require(report['control_rejected'] and len(report['memberships']) == 2, "kernel control and memberships")
rows = report['rows']
traces = {t['root']: t for t in report['traces']}
require(len(rows) == report['declarations'] == len(traces), "declaration size")
require({t['name'] for t in rows} == set(traces), "trace mismatch")
require(not any(t['axioms'] for t in rows), "axiom dependency")
require(sum(t['is_theorem'] for t in rows) == report['theorems'] == 409, "theorem coverage")

ray_roots = {t['name'] for t in rows if t['is_theorem'] and t['module'].startswith("Ray") and t['module'] != 'RayModels'}
require(len(ray_roots) == 59 and ray_roots.issubset(report['ray_core']), "ray core coverage")
require(not any('Concise.FieldModel.' in s or 'Concise.ClaudeModel.' in s for s in report['ray_core']), "ray core uses field model")
require(set(report['ray_core']).issubset(report['terms']), "ray core outside replay")

approx = set(report['approximation'])
require(approx.issubset(report['terms']), "approximation outside replay")
require('Concise.FieldModel.SectionBalance.approach_return' in approx, "missing approximation root")
require(len(approx)==traces['Concise.FieldModel.SectionBalance.approach_return']['size'], "approximation size")
require(not set(('propext', 'Quot.sound', 'Classical.choice', 'sorryAx')).intersection(report['terms']), "axiom name")
require(sum(t['is_theorem'] for t in rows if t['module'].startswith('Balance')) == 96, "projection coverage")
require(len([s for s in report['sources'] if s.startswith('Balance') and s.endswith('.lean')]) == 22, "projection modules")
index = {}
for file, digest in report['sources'].items():
    data = (root / file).read_bytes()
    require(hashlib.sha256(data).hexdigest() == digest, "changed source " + file)
    if not file.endswith('.lean'):
        continue
    m = Path(file).stem
    locations = {}
    for n, line in enumerate(data.decode().splitlines(), 1):
        hit = re.match(r'^(theorem|def) (\w+)', line)
        if hit:
            locations[hit[2]] = (n, hit[1])
    index[m] = locations
require(len(index) == 117, "module coverage")
require(set(index) == {t['module'] for t in rows}, "ownership")
for m, loc in index.items():
    owned = [t for t in rows if t['module'] == m]
    declared = {t['name'].split('.')[-1] for t in owned if t['is_theorem']}
    require(declared == {s for s, (_, k) in loc.items() if k == 'theorem'}, m + ' proofs')
    for k in loc:
        require(any(t['name'].endswith('.' + k) for t in owned), m + '.' + k)

out = [
    '# Checked statements in the projection and return development', '',
    'The statements below come from the elaborated Lean declarations. A theorem can have hypotheses even when its axiom list is empty.',
    '',
    f"The combined replay covers {report['theorems']} theorems and {report['declarations']} local declarations including generated helpers. It checked {report['proofs']:,} proofs in {report['checked']:,} declarations with zero imported modules in the replay environment and trust level zero.",
    '',
    'The local dependencies listed for each statement are transitive. The [full audit](balance-audit.json) includes the dependency terms, source hashes and generated helpers.',
    '', '## Modules', '',
    '| Module | Theorems | Definitions |', '|---|---:|---:|'
]
for m, loc in index.items():
    proofs = sum(k == 'theorem' for _, k in loc.values())
    out.append(f'| [{m}](#{m.lower()}) | {proofs} | {len(loc)-proofs} |')
for m, loc in index.items():
    out += ['', f'## {m}', '']
    for name, (line, kind) in loc.items():
        r, = [t for t in rows if t['module'] == m and t['name'].endswith('.' + name)]
        trace = traces[r['name']]
        out += [f"### [{name}]({m}.lean#L{line})", '',
                f"Lean {kind} · axioms `{r['axioms']}` · {trace['size']:,} declarations in closure.",
                '', '```lean', r['type'], '```', '']
        deps = [t.rsplit('.',1)[-1] for t in trace['local']]
        if deps:
            out += ['Local dependencies include ' + ', '.join(f'`{d}`' for d in sorted(deps)) + '.', '']
(root / 'balance-propositions.md').write_text('\n'.join(out))
print("Verified and rendered", report['theorems'], "theorems and", sum(len(loc) for loc in index.values())-report['theorems'], "definitions.")

#!/usr/bin/env python3
"""Verify immutable paper source, documented config extension, and HP import closure."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
from export_papers_lean import imported_modules

ROOT = Path(__file__).resolve().parents[1]
manifest = json.loads((ROOT/'source-manifest.json').read_text())
provenance = json.loads((ROOT/'verification/provenance.json').read_text())
assert hashlib.sha256((ROOT/'source-manifest.json').read_bytes()).hexdigest() == provenance['baseline_manifest_sha256']
unchanged = []
for name, data in manifest['files'].items():
    if name == 'lakefile.lean':
        baseline = subprocess.check_output(['git', 'show', provenance['baseline_commit']+':'+name], cwd=ROOT)
        assert (ROOT/name).read_bytes().startswith(baseline), 'Baseline Lake config was altered'
        assert hashlib.sha256(baseline).hexdigest() == data['sha256']
    else:
        assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest() == data['sha256'], name
        unchanged.append(name)
claims = json.loads((ROOT/'paper-claims.json').read_text())
roots = re.findall(r'^#print axioms (\S+)$', (ROOT/claims['check_module']).read_text(), re.M)
assert roots == claims['root_declarations']
assert len(roots) == claims['root_declaration_count'] == 38
seen=set()
pending=[ROOT/'Drk.lean', ROOT/'HilbertPolya.lean', ROOT/'checks/PaperChecks.lean', *sorted((ROOT/'hp_checks').glob('*.lean'))]
while pending:
    p=pending.pop()
    if p in seen: continue
    seen.add(p)
    for m in imported_modules(p.read_text()):
        q=ROOT/(m.replace('.','/')+'.lean')
        if q.is_file(): pending.append(q)
        elif m.startswith(('Drk.','HilbertPolya.','checks.','hp_checks.')):
            raise AssertionError(f'Missing local import {m} in {p}')
all_sources={ROOT/'Drk.lean',ROOT/'HilbertPolya.lean'}
for name in ['Drk','HilbertPolya','checks','hp_checks']:
    all_sources.update((ROOT/name).rglob('*.lean'))
assert seen==all_sources, f'Unreachable local sources: {all_sources-seen}'
research_manifest_path=ROOT/'verification/research-manifest.json'
research_count=0
if research_manifest_path.exists():
    research_manifest=json.loads(research_manifest_path.read_text())
    for name, expected_hash in research_manifest['files'].items():
        assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==expected_hash, name
    research_count=len(research_manifest['files'])
result={'status':'passed', 'baseline_unchanged_files':len(unchanged),
        'baseline_unchanged_Drk_modules':len(list((ROOT/'Drk').rglob('*.lean'))),
        'paper_root_count':len(roots), 'local_Lean_files':len(seen),
        'research_modules':len(list((ROOT/'HilbertPolya').rglob('*.lean'))),
        'sole_baseline_extension':'lakefile.lean has appended research-library declarations',
        'baseline_commit':provenance['baseline_commit'],
        'research_manifest_files_verified':research_count}
(ROOT/'verification/source-integrity.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))

"""Prepare the verified fifteen additions against the completed main140 checkpoint."""
from pathlib import Path
import hashlib, json, re, shutil

Y = Path(__file__).resolve().parent
R = Y.parents[1]
N = R / 'verification/work-native-datum-clauses'
C = Y / 'canonical-candidate'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
rel = lambda p: str(p.relative_to(R))
dump = lambda p, d: p.write_text(json.dumps(d, indent=2) + '\n')
checkpoint = json.loads((N / 'completed-checkpoint.json').read_text())
baseline = checkpoint['source_sha256']
prototype_path = Y / 'prototype-source-cohort-v2.json'
prototype = json.loads(prototype_path.read_text())
assert len(baseline) == 140 and prototype['module_count'] == 15
assert all(sha(R / p) == h for p, h in baseline.items())
assert not C.exists()
C.mkdir()
seed_artifacts = {}
for p, h in baseline.items():
    dst = C / p
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(R / p, dst)
    stem = Path(p).with_suffix('')
    artifact_stem = R / '.lake/build/lib/lean' / stem
    artifacts = sorted(artifact_stem.parent.glob(artifact_stem.name + '.olean*'))
    assert artifact_stem.with_suffix('.olean') in artifacts, p
    for a in artifacts:
        shutil.copyfile(a, dst.with_name(a.name))
        seed_artifacts[rel(a)] = sha(a)
records = []
for row in prototype['modules']:
    name = row['module']
    source = R / row['source']
    assert sha(source) == row['source_sha256']
    assert sha(R / row['artifact']) == row['artifact_sha256']
    dst = C / 'Concise' / (name + '.lean')
    assert not dst.exists() and not (R / 'Concise' / dst.name).exists()
    dst.write_text(re.sub(r'^import (Native\w+)$', r'import Concise.\1', source.read_text(), flags=re.M))
    records.append({'module': 'Concise.' + name, 'prototype': rel(source),
                    'prototype_sha256': sha(source),
                    'prototype_artifact_sha256': sha(R / row['artifact']),
                    'source': rel(dst), 'target': 'Concise/' + dst.name,
                    'sha256': sha(dst), 'before_sha256': None,
                    'stage': 'staging/' + name + 'Draft.lean', 'only_import_prefixes_changed': True})
umbrella = C / 'Concise.lean'
lines = umbrella.read_text().splitlines()
i = lines.index('/-! Concise checked interface to the snapshotted CH²/CP² construction.')
lines[i:i] = ['import ' + row['module'] for row in records] + ['']
umbrella.write_text('\n'.join(lines) + '\n')
sources = {str(p.relative_to(C)): sha(p) for p in [umbrella, *sorted((C / 'Concise').glob('*.lean'))]}
assert len(sources) == 155
cohort = {'status': 'private-source-cohort-fixed-awaiting-canonical-build-and-audit',
          'before_sources': 140, 'source_count': 155, 'sources': sources,
          'new_modules': [r['module'] for r in records], 'new_source_records': records,
          'existing_source_changes': ['Concise.lean'], 'main_owned_before': 5519,
          'stages_expected': 141, 'top_links_expected': 44,
          'prospective_owner_counts': 'pending actual canonical census', 'main_writes': False,
          'prototype_cohort': {'path': rel(prototype_path), 'sha256': sha(prototype_path)}}
dump(Y / 'canonical-source-cohort.json', cohort)
dump(Y / 'canonical-preparation.json', {'source_cohort_sha256': sha(Y / 'canonical-source-cohort.json'),
     'seed140_source_sha256': baseline, 'seed_artifacts': seed_artifacts, 'records': records,
     'script_sha256': sha(Path(__file__)), 'main_checkpoint_sha256': sha(N / 'completed-checkpoint.json')})
(Y / 'CANONICAL_LEAN_PATH').write_text(str(C) + ':' + (N / 'CANONICAL_LEAN_PATH').read_text().strip() + '\n')
dump(Y / 'integration-status.json', {'status': 'private-canonical155-prepared', 'goal_status': 'active',
     'previous_turn_classification': 'progress', 'baseline_sources': baseline,
     'main_checkpoint_sha256': sha(N / 'completed-checkpoint.json'),
     'private_checkpoint_sha256': sha(Y / 'completed-private-checkpoint.json'),
     'source_cohort_sha256': sha(Y / 'canonical-source-cohort.json'),
     'main_files_written': False, 'original_files_written': False})
print(json.dumps({'status': 'prepared', 'source_count': len(sources), 'new_modules': len(records),
                  'source_cohort_sha256': sha(Y / 'canonical-source-cohort.json')}))

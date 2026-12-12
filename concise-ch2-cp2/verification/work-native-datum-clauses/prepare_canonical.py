"""Prepare an isolated canonical candidate from the verified 130-source baseline."""
from pathlib import Path
import hashlib, json, re, shutil

N = Path(__file__).resolve().parent
R = N.parents[1]
Q = R / 'verification/work-native-geometry'
C = N / 'canonical-candidate'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
rel = lambda p: str(p.relative_to(R))
dump = lambda p, d: p.write_text(json.dumps(d, indent=2) + '\n')
status = json.loads((N / 'status.json').read_text())
baseline = status['baseline_sources']
assert len(baseline) == 130
assert all(sha(R / p) == h for p, h in baseline.items())
assert not C.exists()
C.mkdir()
seed_artifacts = {}
for p, h in baseline.items():
    dst = C / p
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(R / p, dst)
    stem = Path(p).with_suffix('')
    source_stem = R / '.lake/build/lib/lean' / stem
    artifacts = sorted(source_stem.parent.glob(source_stem.name + '.olean*'))
    assert source_stem.with_suffix('.olean') in artifacts, p
    for a in artifacts:
        shutil.copyfile(a, dst.with_name(a.name))
        seed_artifacts[rel(a)] = sha(a)
areas = [('ideal', 'NativeIdealCore'), ('ideal', 'NativeIdealSemantics'),
         ('unique', 'NativeUniquePairCore'), ('unique', 'NativeUniquePairSemantics'),
         ('codecs', 'NativeUniquePairCodecs'), ('companion', 'NativeCompanionCore'),
         ('companion', 'NativeCompanionMeaning'), ('companion', 'NativeUniquePairInterpretation'),
         ('companion', 'NativeUniquePairMembership'), ('companion', 'NativeCompanionMembership')]
records = []
for area, name in areas:
    prototype = N / area / (name + '.lean')
    dst = C / 'Concise' / (name + '.lean')
    assert not dst.exists() and not (R / 'Concise' / dst.name).exists()
    text = re.sub(r'^import (Native\w+)$', r'import Concise.\1', prototype.read_text(), flags=re.M)
    dst.write_text(text)
    records.append({'module': 'Concise.' + name, 'prototype': rel(prototype),
                    'prototype_sha256': sha(prototype),
                    'prototype_artifact_sha256': sha(prototype.with_suffix('.olean')),
                    'source': rel(dst), 'target': 'Concise/' + dst.name,
                    'sha256': sha(dst), 'before_sha256': None,
                    'stage': 'staging/' + name + 'Draft.lean',
                    'only_import_prefixes_changed': True})
umbrella = C / 'Concise.lean'
lines = umbrella.read_text().splitlines()
insertion = lines.index('/-! Concise checked interface to the snapshotted CH²/CP² construction.')
lines[insertion:insertion] = ['import Concise.' + name for _, name in areas] + ['']
umbrella.write_text('\n'.join(lines) + '\n')
sources = {str(p.relative_to(C)): sha(p) for p in [umbrella, *sorted((C / 'Concise').glob('*.lean'))]}
assert len(sources) == 140
cohort = {'status': 'private-source-cohort-fixed-awaiting-canonical-build-and-audit',
          'before_sources': 130, 'source_count': 140, 'sources': sources,
          'new_modules': [r['module'] for r in records], 'new_source_records': records,
          'existing_source_changes': ['Concise.lean'], 'main_owned_before': 5192,
          'stages_expected': 126, 'top_links_expected': 43,
          'prospective_owner_counts': 'pending actual canonical census', 'main_writes': False}
dump(N / 'canonical-source-cohort.json', cohort)
dump(N / 'canonical-preparation.json', {'source_cohort_sha256': sha(N / 'canonical-source-cohort.json'),
     'seed130_source_sha256': baseline, 'seed_artifacts': seed_artifacts,
     'records': records, 'script_sha256': sha(Path(__file__))})
(N / 'CANONICAL_LEAN_PATH').write_text(str(C) + ':' + (Q / 'CANONICAL_LEAN_PATH').read_text().strip() + '\n')
status.update(status='private-companion-membership-compiled-auditing',
              canonical_source_cohort_sha256=sha(N / 'canonical-source-cohort.json'))
dump(N / 'status.json', status)
print(json.dumps({'status': 'prepared', 'source_count': len(sources), 'new_modules': len(records),
                  'source_cohort_sha256': sha(N / 'canonical-source-cohort.json')}))

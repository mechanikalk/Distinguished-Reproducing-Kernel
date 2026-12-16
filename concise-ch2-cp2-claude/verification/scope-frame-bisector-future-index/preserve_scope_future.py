"""Preserve the frozen record-list future manifest without modifying it."""
from pathlib import Path
import hashlib
import importlib.util
import json

D = Path('/private/tmp/CH2ConstructiveCompletenessScope')
R = Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
P = R / 'verification/next-constructive-scope-completeness-checkpoint'
EXPECTED = 'f160872ec8151353f49a15a9d658100e6d74a3603dedb6d80f2a60ec2c4f118b'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
manifest = D / 'manifest.json'
assert sha(manifest) == EXPECTED
data = json.loads(manifest.read_text())
assert data['status'] == 'passed-private-future-only'
files = data['files']
assert len(files) == 109 and len({r['path'] for r in files}) == 109
for row in files:
    assert set(row) == {'path', 'sha256', 'bytes'}
    name = Path(row['path'])
    assert not name.is_absolute() and '..' not in name.parts
    source = D / name
    assert source.is_file() and not source.is_symlink()
    assert source.stat().st_size == row['bytes'] and sha(source) == row['sha256']
spec = importlib.util.spec_from_file_location('preserve', '/private/tmp/CH2DomainFrameRoot/preserve_checkpoint.py')
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
rows = [module.copy(manifest, P / manifest.name, EXPECTED)]
rows += [module.copy(D / row['path'], P / row['path'], row['sha256']) for row in files]
output = P / 'relocation.json'
text = json.dumps({'manifest_sha256': EXPECTED, 'files': rows}, indent=2) + '\n'
if output.exists():
    assert output.read_text() == text
else:
    output.write_text(text)
print(json.dumps({'preserved': str(P), 'files': len(rows), 'relocation_sha256': sha(output)}))

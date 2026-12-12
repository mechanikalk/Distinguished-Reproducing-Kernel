"""Document exact collector adaptation, without rebuilding any module."""
from pathlib import Path
import hashlib,json
A=Path(__file__).resolve().parent
J=A.parents[1]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
p=json.loads((A/'collector-provenance.json').read_text())
assert sha(Path(p['template']))==p['template_sha256']
assert sha(A/'Audit.lean')==p['collector_sha256']
print('Collector provenance verified')

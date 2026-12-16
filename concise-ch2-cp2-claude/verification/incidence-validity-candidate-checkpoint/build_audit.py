"""Assemble the generated configuration, audited body, and public signatures."""
from pathlib import Path
import json

D = Path(__file__).resolve().parent
headers = json.loads((D / 'source-headers.json').read_text())
source = ((D / 'generated-head.txt').read_text() +
          (D / 'audit-tail.txt').read_text() + '\n' +
          ''.join('#check ' + h['name'] + '\n' for h in headers))
assert source.count('end ConciseValidityAudit') == 1
assert source.count('run_cmd do') == 1
(D / 'Audit.lean').write_text(source)
(D / 'AuditSyntax.lean').write_text(source.replace(
    'run_cmd do', 'def auditSyntaxValidation : CommandElabM Unit := do'))

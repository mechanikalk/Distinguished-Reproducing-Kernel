from pathlib import Path
import json,hashlib
D=Path(__file__).resolve().parent;old='Concise.FrameCompletionExtensionDraft';new='Concise.FrameCompletionExtension'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
base=json.loads((D/'predecessor-source-signatures.json').read_text());newdata=json.loads(json.dumps(base).replace(old,new))
source=(D/'Concise/FrameCompletionExtension.lean').read_text().splitlines()
for row in newdata['rows']:
 h=row['source_header'];assert '\n'.join(source[row['line']-1:row['line']-1+len(h.splitlines())]).startswith(h)
 row['source_header_sha256']=hashlib.sha256(h.encode()).hexdigest()
assert len(newdata['rows'])==24
(D/'source-signatures.json').write_text(json.dumps(newdata,indent=2)+'\n')
specs=json.loads((D/'route-config.json').read_text());assert len(specs)==7
normal=[{k:s.get(k,[]) for k in ['root','required','forbidden','forbidden_prefixes','forbidden_name_fragments']} for s in specs]
(D/'main-route-config.json').write_text(json.dumps(normal,indent=2)+'\n')
print('metadata ready',sha(D/'main-route-config.json'))

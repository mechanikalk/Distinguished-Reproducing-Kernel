from pathlib import Path
import re,json,hashlib
D=Path(__file__).resolve().parent;R=D.parents[2];A=D/'joint-audit';A.mkdir()
mods=['NativeScalarOperatorRing','NativeScalarPolynomialMeaning','NativeScalarEqualityMeaning','NativeScalarReflectionMeaning','NativeScalarGuardFreeMeaning','NativeScalarProofRestriction','NativeScalarJointGuardFree','NativeScalarJointMeaning'];template=R/'verification/work-native-joint-integration/nativejoint-integration-audit-proof-only/Audit.lean';s=template.read_text();s='\n'.join('import '+m for m in mods)+'\n'+s[s.index('import Lean'):]
s=s.replace('NativeJointMainIntegrationAudit','NativeScalarFoundationsAudit')
s=re.sub(r'#\[`NativeJoint,.*?\]', '#['+', '.join('`'+m for m in mods)+']',s)
(A/'Audit.lean').write_text(s)
probe='\n'.join('import '+m for m in mods)+'''\nimport Lean
open Lean Elab Command in
run_cmd do
  let some out ← IO.getEnv "NATIVEJOINT_AUDIT_DIR" | throwError "Output required"
  let env ← getEnv
  IO.FS.writeFile (System.FilePath.mk out / "probe-imports.json") (Json.pretty <| toJson (env.header.moduleNames.map Name.toString))
'''
(A/'Probe.lean').write_text(probe)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
(A/'adaptation.json').write_text(json.dumps({'template':str(template),'template_sha256':sha(template),'owned_modules':mods,'changes':['explicit eight imports/ownership/planned set','audit namespace only'],'scope':'Same complete type/body/inductive/quotient edges and builtin/memo axiom collector.'},indent=2)+'\n')

from pathlib import Path
import hashlib,json,re
D=Path(__file__).resolve().parent;J=D.parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
s=(J/'adjoint-certificates-audit/Audit.lean').read_text();a=s.index('import Lean');s='import NativeJointSpecificationMembership\n'+s[a:]
s=s.replace('NativeJointAdjointCertificatesAudit','NativeJointMembershipAudit').replace(str(J/'adjoint-certificates-audit'),str(D))
s=s.replace('| some (.quotInfo _) => ⟨#[], false, "quotient"⟩','| some (.quotInfo v) => ⟨v.type.getUsedConstants, false, "quotient"⟩')
a=s.index('if #[ `NativeJointCertificateBuilders');b=s.index(' ].contains',a);s=s[:a]+'if #[ `NativeJointSectionInterpretation, `NativeJointMembership, `NativeJointSpecificationMembership'+s[b:]
s=s.replace('adjoint certificate owners','native joint membership owners')
a=s.index('  let names :=');s=s[:a]+'''  let historical := env.constants.toList.filterMap fun (n, info) => do
    match info with
    | .thmInfo _ => do
      let idx ← env.getModuleIdxFor? n
      let m := env.header.moduleNames[idx]!
      if m.toString.startsWith "Drk." then
        some <| Json.mkObj [("name",toJson n.toString),("module",toJson m.toString)]
      else none
    | _ => none
  IO.FS.writeFile (directory / "imported-drk-theorem-inventory.json") (Json.pretty <| toJson historical)
'''+s[a:]
(D/'Audit.lean').write_text(s)
(D/'collector-provenance.json').write_text(json.dumps({'template':str(J/'adjoint-certificates-audit/Audit.lean'),'template_sha256':sha(J/'adjoint-certificates-audit/Audit.lean'),'collector_sha256':sha(D/'Audit.lean'),'changes':['Replace imports and exact three-owner module inventory.','Export actual imported Drk theorem inventory for explicit source-context accounting.','Include quotient type edges in complete graph; builtin/memo agreement remains mandatory for every owned declaration.','Change only output directory/log label otherwise.']},indent=2)+'\n')

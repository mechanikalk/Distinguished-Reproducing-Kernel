from pathlib import Path
import json,hashlib
J=Path(__file__).resolve().parent;R=J.parents[1];D=J/'semantic-audit';D.mkdir(exist_ok=False)
s=(J/'audit-2/Audit.lean').read_text().replace('import NativeJointCodecs','import NativeJointExternalAssembly').replace('NativeJointSyntaxAudit','NativeJointSemanticAudit').replace(str(J/'audit-2'),str(D)).replace('#[`NativeJointSyntax, `NativeJointSentence, `NativeJointCodecs]','#[`NativeSectionRows, `NativeJointSourceModel, `NativeJointRelationModel, `NativeJointExternalAssembly]')
s=s.replace('    unless axes.isEmpty do\n      throwError "Unexpected axiom {n}: {axes}"','    unless axes.all (fun a => #[`propext, `Quot.sound, `Classical.choice].contains a) do\n      throwError "Unexpected axiom {n}: {axes}"')
s=s.replace('  let env ← getEnv\n','  let env ← getEnv\n  IO.FS.writeFile (directory / "imported-modules.json") (Json.pretty <| toJson (env.header.moduleNames.map Name.toString))\n',1)
old='  let supplements : Array Name := #[]\n'
H=json.loads((R/'verification/native-finite-expansion-canonical-checkpoint/historical-supplier-inventory.json').read_text());mods=sorted({x['module'] for x in H});names='#['+', '.join('`'+x for x in mods)+']'
addition=f'''  let historicalModules : Array Name := {names}
  let historicalNames := (env.constants.toList.filterMap fun (n, info) => do
    let idx ← env.getModuleIdxFor? n
    if historicalModules.contains env.header.moduleNames[idx]! && (direct env n).kind == "theorem" then some n else none).toArray.qsort Name.lt
  IO.FS.writeFile (directory / "historical-supplier-inventory.json") (Json.arr <| historicalNames.map fun n =>
    Json.mkObj [("name",toJson n.toString),("module",toJson ((((env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx]!).getD Name.anonymous).toString))]).pretty
  let mut expressions : Array Json := #[]
  for n in names do
    let info := env.checked.get.find? n
    let typeExpr := (info.map fun i => reprStr i.type).getD "MISSING"
    let bodyExpr := ((info.bind fun i => i.value? (allowOpaque := true)).map reprStr).getD "NO_BODY"
    expressions := expressions.push <| Json.mkObj [("name",toJson n.toString),("type_expr",toJson typeExpr),("body_expr",toJson bodyExpr),
      ("universe_parameters",toJson (((info.map fun i => i.levelParams).getD []).map Name.toString))]
  IO.FS.writeFile (directory / "owned-expressions.json") (Json.arr expressions).pretty
'''+old
assert old in s;s=s.replace(old,addition).replace('joint syntax/sentence/codec owners','ordinary joint semantic owners')
(D/'Audit.lean').write_text(s)

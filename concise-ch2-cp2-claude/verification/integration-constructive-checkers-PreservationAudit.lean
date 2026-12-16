import Lean
import Concise.ConstructiveTraceChecker
import TraceInference
set_option maxHeartbeats 0
open Lean Elab Command

def oldName (n : Name) : Name :=
  (n.toString.replace "_private.Concise.ConstructiveTraceChecker." "_private.TraceInference."
    |>.replace "_private.Concise.ConstructiveTreeChecker." "_private.ConstructiveBridge."
    |>.replace "_private.Concise.OptionLeafCore." "_private.OptionLeafCore."
    |>.replace "Concise.ConstructiveTraceChecker." "TraceInferenceConstructive."
    |>.replace "Concise.ConstructiveTreeChecker." "CheckerConstructiveBridge."
    |>.replace "Concise.OptionLeafCore." "CheckerLeafCore.").toName

partial def normalized : Expr → Expr
  | .const n ls => .const (oldName n) ls
  | .mdata _ body => normalized body
  | .app fn arg => .app (normalized fn) (normalized arg)
  | .lam n type body bi => .lam n (normalized type) (normalized body) bi
  | .forallE n type body bi => .forallE n (normalized type) (normalized body) bi
  | .letE n type value body nondep => .letE n (normalized type) (normalized value) (normalized body) nondep
  | .proj type idx body => .proj (oldName type) idx (normalized body)
  | e => e

def declValue : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[`Concise.OptionLeafCore, `Concise.ConstructiveTreeChecker, `Concise.ConstructiveTraceChecker]
  let mut rows : Array Json := #[]
  for (n,info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless modules.contains env.header.moduleNames[idx]! do continue
    let previous := oldName n
    let some old := env.checked.get.find? previous | throwError "Missing frozen declaration {previous}"
    unless normalized info.type == normalized old.type do throwError "Signature changed: {n}"
    let valueEqual := (declValue info).map normalized == (declValue old).map normalized
    unless valueEqual do throwError "Body changed after namespace rewrite: {n}"
    rows := rows.push (Json.mkObj [("canonical",toJson n.toString),("staged",toJson previous.toString),
      ("signature_exact",toJson true),("body_exact",toJson true)])
  unless rows.size == 94 do throwError "Unexpected correspondence count {rows.size}"
  IO.FS.writeFile "/private/tmp/CH2ConstructiveIntegration/compiled-preservation.json" (Json.arr rows).pretty
  logInfo m!"All {rows.size} owned declaration types and bodies exactly preserved under namespace/import renaming"

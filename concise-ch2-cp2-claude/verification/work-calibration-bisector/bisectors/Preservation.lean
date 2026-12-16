import Lean
import PairingMap
import Concise.PairingPreservingMaps
set_option maxHeartbeats 0
open Lean Elab Command
namespace BisectorReadoutsPreservation

def rename (n : Name) : Name :=
  (((n.toString.replace "Concise.BisectorReadoutsDraft" "Concise.BisectorReadouts").replace
    "_private.PairingMap." "_private.Concise.PairingPreservingMaps.").replace
    "_private.BisectorReadouts." "_private.Concise.BisectorReadouts.").toName

partial def normalize : Expr → Expr
  | .const n us => .const (rename n) us
  | .app f a => .app (normalize f) (normalize a)
  | .lam _ t b bi => .lam .anonymous (normalize t) (normalize b) bi
  | .forallE _ t b bi => .forallE .anonymous (normalize t) (normalize b) bi
  | .letE _ t v b nd => .letE .anonymous (normalize t) (normalize v) (normalize b) nd
  | .mdata _ b => normalize b
  | .proj n i b => .proj (rename n) i (normalize b)
  | other => other

def value? : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

def kind : ConstantInfo → String
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | _ => "other"

run_cmd do
  let env ← getEnv
  let mut original : Array Name := #[]
  let mut canonical : Array Name := #[]
  for (n,_) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx]!
    if #[`BisectorReadouts, `PairingMap].contains owner then original := original.push n
    if #[`Concise.BisectorReadouts, `Concise.PairingPreservingMaps].contains owner then canonical := canonical.push n
  unless original.size == 27 && canonical.size == 27 do
    throwError "Wrong two-package inventory {original.size}/{canonical.size}"
  let mut rows : Array Json := #[]
  let mut passed := true
  for n in original.qsort Name.lt do
    let nn := rename n
    unless canonical.contains nn do throwError "Missing renamed owned declaration {n} → {nn}"
    let some a := env.find? n | throwError "Missing old declaration"
    let some b := env.find? nn | throwError "Missing new declaration"
    let teq := normalize a.type == normalize b.type
    let veq := (value? a).map normalize == (value? b).map normalize
    let ueq := a.levelParams == b.levelParams
    let keq := kind a == kind b
    if !(teq && veq && ueq && keq) then passed := false
    rows := rows.push <| Json.mkObj [("old_name",toJson n.toString),("name",toJson nn.toString),
      ("type",toJson teq),("body",toJson veq),("universes",toJson ueq),("kind",toJson keq)]
  liftIO <| IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-calibration-bisector/bisectors/preservation-lean.json"
    (Json.pretty <| Json.mkObj [("status",toJson (if passed then "passed" else "failed")),
      ("original_owned",toJson original.size),("canonical_owned",toJson canonical.size),
      ("normalization",toJson "Explicit namespace/module renaming; binder names ignored and Expr metadata removed. All other Expr constructors, constants, literals, binder info and universe parameters retained."),
      ("rows",toJson rows)])
  logInfo m!"Preserved {rows.size} types/bodies/universes/kinds; passed={passed}"
  unless passed do throwError "Canonical expression preservation failed"
end BisectorReadoutsPreservation

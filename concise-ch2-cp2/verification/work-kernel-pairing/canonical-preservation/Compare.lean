import Lean
set_option maxHeartbeats 0
open Lean Elab Command

namespace PairingCanonicalPreservation
def owned (env : Environment) (modules : Array Name) : Array Name :=
  (env.constants.toList.filterMap fun (n, _) => do
    let idx ← env.getModuleIdxFor? n
    if modules.contains env.header.moduleNames[idx]! then some n else none).toArray.qsort Name.lt

def owner (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx]!.toString
  | none => "<none>"

def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | _ => "unexpected"

def metadataEq (a b : ConstantInfo) : Bool :=
  match a, b with
  | .thmInfo x, .thmInfo y => x.all == y.all
  | .defnInfo x, .defnInfo y => x.hints == y.hints && x.safety == y.safety && x.all == y.all
  | _, _ => false

run_cmd do
  let oldPath ← IO.FS.readFile "OLD_LEAN_PATH"
  let newPath ← IO.FS.readFile "NEW_LEAN_PATH"
  let originalPath ← liftIO searchPathRef.get
  liftIO <| searchPathRef.set ((oldPath.trimAscii.toString.splitOn ":").map System.FilePath.mk ++ originalPath)
  let old ← liftIO <| importModules #[{module := `PairingMember}, {module := `NoncompactPairingMember}] {} 0
  liftIO <| searchPathRef.set ((newPath.trimAscii.toString.splitOn ":").map System.FilePath.mk ++ originalPath)
  let new ← liftIO <| importModules #[{module := `Concise.PairingMember}, {module := `Concise.NoncompactPairingMember}] {} 0
  liftIO <| searchPathRef.set originalPath
  let before := owned old #[`PairingRecovery, `PairingMember, `NoncompactPairing, `NoncompactPairingMember]
  let after := owned new #[`Concise.PairingRecovery, `Concise.PairingMember, `Concise.NoncompactPairing, `Concise.NoncompactPairingMember]
  unless before.size == 33 && before == after do throwError "Canonical owner census mismatch {before.size}/{after.size}"
  let mut rows : Array Json := #[]
  let mut passed := true
  for n in before do
    let some a := old.find? n | throwError "Missing old declaration {n}"
    let some b := new.find? n | throwError "Missing new declaration {n}"
    let typeEq := a.type == b.type
    let bodyEq := a.value? (allowOpaque := true) == b.value? (allowOpaque := true)
    let levelsEq := a.levelParams == b.levelParams
    let metaEq := metadataEq a b
    let ownerEq := owner new n == "Concise." ++ owner old n
    let ok := typeEq && bodyEq && levelsEq && metaEq && ownerEq && kind a == kind b
    if !ok then passed := false
    rows := rows.push <| Json.mkObj [("name", toJson n.toString),
      ("old_owner", toJson (owner old n)), ("new_owner", toJson (owner new n)),
      ("raw_type_equal", toJson typeEq), ("raw_body_equal", toJson bodyEq),
      ("universes_equal", toJson levelsEq), ("metadata_equal", toJson metaEq),
      ("expected_owner_transfer", toJson ownerEq), ("kind", toJson (kind a)), ("passed", toJson ok)]
  IO.FS.writeFile "comparison.json" <| (Json.mkObj [("passed", toJson passed),
    ("owned_declarations", toJson before.size), ("rows", toJson rows)]).pretty
  unless passed do throwError "Canonical expression preservation failed; inspect comparison.json"
end PairingCanonicalPreservation

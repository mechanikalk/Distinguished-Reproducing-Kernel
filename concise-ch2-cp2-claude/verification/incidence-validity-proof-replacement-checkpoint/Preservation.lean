import Lean
set_option maxHeartbeats 0
open Lean Elab Command
namespace CanonicalPreservation

def rename (n : Name) : Name := n

partial def normalize : Expr → Expr
  | .const n us => .const (rename n) us
  | .app f a => .app (normalize f) (normalize a)
  | .lam _ t b bi => .lam .anonymous (normalize t) (normalize b) bi
  | .forallE _ t b bi => .forallE .anonymous (normalize t) (normalize b) bi
  | .letE _ t v b nd => .letE .anonymous (normalize t) (normalize v) (normalize b) nd
  | .mdata _ b => normalize b
  | .proj n i b => .proj (rename n) i (normalize b)
  | other => other

def kind : ConstantInfo → String
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"
  | .axiomInfo _ => "axiom"

def namesEq (a b : List Name) : Bool := a.map rename == b.map rename

def rulesNorm (a : List RecursorRule) : List RecursorRule :=
  a.map fun r => {r with ctor := rename r.ctor, rhs := normalize r.rhs}

def metadataEq (a b : ConstantInfo) : Bool :=
  match a,b with
  | .defnInfo x,.defnInfo y => x.hints == y.hints && x.safety == y.safety && namesEq x.all y.all
  | .thmInfo x,.thmInfo y => namesEq x.all y.all
  | .opaqueInfo x,.opaqueInfo y => x.isUnsafe == y.isUnsafe && namesEq x.all y.all
  | .inductInfo x,.inductInfo y =>
      x.numParams == y.numParams && x.numIndices == y.numIndices && namesEq x.all y.all &&
      namesEq x.ctors y.ctors && x.numNested == y.numNested && x.isRec == y.isRec &&
      x.isUnsafe == y.isUnsafe && x.isReflexive == y.isReflexive
  | .ctorInfo x,.ctorInfo y => rename x.induct == rename y.induct && x.cidx == y.cidx &&
      x.numParams == y.numParams && x.numFields == y.numFields && x.isUnsafe == y.isUnsafe
  | .recInfo x,.recInfo y => namesEq x.all y.all && x.numParams == y.numParams &&
      x.numIndices == y.numIndices && x.numMotives == y.numMotives && x.numMinors == y.numMinors &&
      rulesNorm x.rules == rulesNorm y.rules && x.k == y.k && x.isUnsafe == y.isUnsafe
  | _,_ => kind a == kind b

def owned (env : Environment) (modules : Array Name) : Array Name :=
  (env.constants.toList.filterMap fun (n,_) => do
    let idx ← env.getModuleIdxFor? n
    if modules.contains env.header.moduleNames[idx]! then some n else none).toArray.qsort Name.lt

def refs (e : Expr) : Array String := (e.getUsedConstants.qsort Name.lt).map Name.toString

def owner (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx]!.toString
  | none => "<none>"

run_cmd do
  let originalPath ← liftIO searchPathRef.get
  liftIO <| searchPathRef.set ((System.FilePath.mk "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-construction-validity/frozen") :: originalPath)
  let old ← liftIO <| importModules #[{module := `Concise.ProjectiveFrameCalibration},{module := `Concise.FieldIncidenceSolution},{module := `Concise.PowerCertificateSolution}] {} 0
  liftIO <| searchPathRef.set originalPath
  let new ← liftIO <| importModules #[{module := `Concise.ProjectiveFrameCalibration},{module := `Concise.FieldIncidenceSolution},{module := `Concise.PowerCertificateSolution}] {} 0
  let modules := #[`Concise.FieldIncidenceSolution,`Concise.FrameCompletion,`Concise.FrameCompletionExtension,`Concise.IncidenceSolution,`Concise.PowerCertificateSemantics,`Concise.PowerCertificateSolution,`Concise.ProjectiveFrameCalibration,`Concise.SignedIncidenceSolution]
  let changed := #[`Concise.IncidenceSolution.carried_coordinates_of_formulas,`Concise.SignedIncidenceSolution.carried_coordinates_of_formulas,`Concise.FieldIncidenceSolution.carried_reciprocal_of_formula,`Concise.FieldIncidenceSolution.carried_division_of_formula,`Concise.PowerCertificateSemantics.power_valid_of_formula]
  let before := owned old modules
  let after := owned new modules
  let missing := before.filter (fun n => (new.find? n).isNone)
  let retired := before.filter (!after.contains ·)
  let added := after.filter (!before.contains ·)
  for n in changed do
    unless before.contains n && after.contains n do throwError "Changed public endpoint missing {n}"
  let mut rows : Array Json := #[]
  let mut passed := true
  for n in before do
    let some a := old.find? n | throwError "Missing old owner"
    let oldBody := a.value? (allowOpaque := true)
    match new.find? n with
    | none =>
      rows := rows.push <| Json.mkObj [("name",toJson n.toString),("missing_from_new_environment",toJson true),
        ("old_owner",toJson (owner old n)),("old_kind",toJson (kind a)),
        ("old_type_references",toJson (refs a.type)),
        ("old_body_references",toJson ((oldBody.map refs).getD #[]))]
    | some b =>
      let newBody := b.value? (allowOpaque := true)
      let teq := a.type == b.type
      let tneq := normalize a.type == normalize b.type
      let veq := oldBody.map normalize == newBody.map normalize
      let ueq := a.levelParams == b.levelParams
      let keq := kind a == kind b
      let meq := metadataEq a b
      let trEq := refs a.type == refs b.type
      let brEq := oldBody.map refs == newBody.map refs
      let intentional := changed.contains n
      if !(teq && tneq && ueq && keq && meq && trEq &&
          (if intentional then !veq else veq && brEq)) then passed := false
      rows := rows.push <| Json.mkObj [("name",toJson n.toString),("missing_from_new_environment",toJson false),
        ("old_owner",toJson (owner old n)),("new_owner",toJson (owner new n)),
        ("old_kind",toJson (kind a)),("new_kind",toJson (kind b)),
        ("raw_type_equal",toJson teq),("normalized_type_equal",toJson tneq),
        ("normalized_body_equal",toJson veq),("universes_equal",toJson ueq),("kind_equal",toJson keq),
        ("metadata_equal",toJson meq),("type_references_equal",toJson trEq),
        ("body_references_equal",toJson brEq),("intentional_body_change",toJson intentional),
        ("old_type_references",toJson (refs a.type)),("new_type_references",toJson (refs b.type)),
        ("old_body_references",toJson ((oldBody.map refs).getD #[])),
        ("new_body_references",toJson ((newBody.map refs).getD #[]))]
  let mut newRows : Array Json := #[]
  for n in after do
    let some c := new.find? n | throwError "Missing new owner"
    newRows := newRows.push <| Json.mkObj [("name",toJson n.toString),("owner",toJson (owner new n)),
      ("kind",toJson (kind c)),("type_references",toJson (refs c.type)),
      ("body_references",toJson (((c.value? (allowOpaque := true)).map refs).getD #[]))]
  liftIO <| IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-construction-validity/semantics/concise-preservation/preservation.json" (Json.pretty <| Json.mkObj [
    ("status",toJson (if passed then "passed-survivor-preservation-census-review-required" else "failed")),
    ("old_owned_count",toJson before.size),("new_owned_count",toJson after.size),
    ("retired_from_owned",toJson (retired.map Name.toString)),("added_to_owned",toJson (added.map Name.toString)),
    ("missing_from_new_environment",toJson (missing.map Name.toString)),
    ("allowed_changed_bodies",toJson (changed.map Name.toString)),("rows",toJson rows),("new_owned_rows",toJson newRows)])
  logInfo m!"Preservation passed={passed}: {before.size} old owners, {after.size} new owners, {missing.size} absent names"
  unless passed do throwError "Unexpected surviving declaration change"
end CanonicalPreservation

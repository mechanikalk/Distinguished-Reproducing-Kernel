import Lean
set_option maxHeartbeats 0
open Lean Elab Command
namespace CanonicalPreservation

def rename (n : Name) : Name :=
  (((n.toString.replace "ScopeCompletenessLegacyDraft" "ScopeCompletenessLegacy").replace
    "_private.ScopeCompletenessDraft." "_private.Concise.ConstructiveScopeCompleteness.").replace
    "_private.LegacyDomain." "_private.Concise.ConstructiveScopeLegacy.").toName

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

run_cmd do
  let old ← liftIO <| importModules #[{module := `LegacyDomain}] {} 0
  let new ← liftIO <| importModules #[{module := `Concise.ConstructiveScopeLegacy}] {} 0
  let before := owned old #[`ScopeCompletenessDraft, `LegacyDomain]
  let after := owned new #[`Concise.ConstructiveScopeCompleteness, `Concise.ConstructiveScopeLegacy]
  unless before.size == 96 && after.size == 96 do
    throwError "Wrong owner census {before.size}/{after.size}"
  let mut rows : Array Json := #[]
  let mut passed := true
  for n in before do
    let nn := rename n
    unless after.contains nn do throwError "Missing renamed owner {n} -> {nn}"
    let some a := old.find? n | throwError "Missing old owner"
    let some b := new.find? nn | throwError "Missing new owner"
    let teq := normalize a.type == normalize b.type
    let veq := (a.value? (allowOpaque := true)).map normalize == (b.value? (allowOpaque := true)).map normalize
    let ueq := a.levelParams == b.levelParams
    let keq := kind a == kind b
    let meq := metadataEq a b
    if !(teq && veq && ueq && keq && meq) then passed := false
    rows := rows.push <| Json.mkObj [("old_name",toJson n.toString),("name",toJson nn.toString),
      ("type",toJson teq),("body",toJson veq),("universes",toJson ueq),("kind",toJson keq),
      ("metadata_and_recursor_rules",toJson meq),("raw_type_equal",toJson (a.type == b.type)),
      ("raw_body_equal",toJson (a.value? (allowOpaque := true) == b.value? (allowOpaque := true)))]
  liftIO <| IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-calibration-bisector/direct-scope/canonical-preservation.json" (Json.pretty <| Json.mkObj [
    ("status",toJson (if passed then "passed" else "failed")),("original_owned",toJson before.size),
    ("canonical_owned",toJson after.size),("normalization",toJson "Explicit module-private and legacy namespace renaming; binder names ignored and Expr metadata removed. Full types, values, universe parameters, kind metadata and recursor reduction rules compared in separate imported environments; no proof normalization or weakening."),
    ("rows",toJson rows)])
  logInfo m!"Preserved {rows.size} declarations; passed={passed}"
  unless passed do throwError "Full canonical preservation failed"
end CanonicalPreservation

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

run_cmd do
  let originalPath ← liftIO searchPathRef.get
  liftIO <| searchPathRef.set ((System.FilePath.mk "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-calibration-bisector/future-concise-compatibility/baseline") :: originalPath)
  let old ← liftIO <| importModules #[{module := `Concise.SolutionMembership}] {} 0
  liftIO <| searchPathRef.set originalPath
  let new ← liftIO <| importModules #[{module := `Concise.SolutionMembership}] {} 0
  liftIO <| searchPathRef.set originalPath
  let modules := #[`Concise.ConstructiveCompleteness,`Concise.SolutionMembership]
  let before := owned old modules
  let after := owned new modules
  unless before.size == 28 && after.size == 22 do throwError "Wrong census {before.size}/{after.size}"
  let changed := `Concise.ConstructiveCompleteness.traceSupported_derivation
  let retired := before.filter (!after.contains ·)
  unless retired.size == 6 && retired.all (·.toString.startsWith "Concise.ConstructiveCompleteness.traceSupported_derivation.") do throwError "Unexpected retirement {retired}"
  let mut rows : Array Json := #[]
  let mut passed := true
  for n in after do
    unless before.contains n do throwError "Unexpected added owner {n}"
    let some a := old.find? n | throwError "Missing old owner"
    let some b := new.find? n | throwError "Missing new owner"
    let teq := a.type == b.type
    let veq := (a.value? (allowOpaque := true)).map normalize == (b.value? (allowOpaque := true)).map normalize
    let ueq := a.levelParams == b.levelParams
    let keq := kind a == kind b
    let meq := metadataEq a b
    if !(teq && ueq && keq && meq && (if n == changed then !veq else veq)) then passed := false
    rows := rows.push <| Json.mkObj [("name",toJson n.toString),("raw_type_equal",toJson teq),
      ("normalized_body_equal",toJson veq),("universes_equal",toJson ueq),("kind_equal",toJson keq),
      ("metadata_equal",toJson meq),("intentional_body_change",toJson (n == changed))]
  liftIO <| IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-calibration-bisector/future-concise-compatibility/preservation.json" (Json.pretty <| Json.mkObj [
    ("status",toJson (if passed then "passed" else "failed")),("old_owned_count",toJson before.size),("future_owned_count",toJson after.size),("retired_owners",toJson (retired.map Name.toString)),
    ("scope",toJson "All four retained ConstructiveCompleteness and 18 freshly recompiled SolutionMembership declarations retain exact raw types, universe parameters, kinds and metadata. Only traceSupported_derivation body changes; other 21 bodies match modulo binder names and Expr metadata. Six former generated proof auxiliaries retire."),
    ("rows",toJson rows)])
  logInfo m!"Concise compatibility 22-declaration comparison passed={passed}"
  unless passed do throwError "Unexpected declaration change"
end CanonicalPreservation

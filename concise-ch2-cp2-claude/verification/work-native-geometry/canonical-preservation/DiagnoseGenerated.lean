import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Lean Elab Command
namespace NativeCanonicalPreservation
def stems : Array String := #["NativeGeometryCore","NativeQuadranceCore","NativeGeometryCodecs","NativeGeometryMeaning","NativeGeometrySemantics","NativeQuadranceMeaning","NativeGeometryPacket","NativeGeometryInterpretation","NativeGeometryMembership","NativeQuadranceMembership","NativeGeometryCarried"]
def rename : Name → Name
  | .str (.str .anonymous "_private") s =>
      if stems.contains s then .str (.str (.str .anonymous "_private") "Concise") s
      else .str (.str .anonymous "_private") s
  | .str p s => .str (rename p) s
  | .num p i => .num (rename p) i
  | .anonymous => .anonymous
partial def renameExpr : Expr → Expr
  | .const n us => .const (rename n) us
  | .app f a => .app (renameExpr f) (renameExpr a)
  | .lam n t b bi => .lam n (renameExpr t) (renameExpr b) bi
  | .forallE n t b bi => .forallE n (renameExpr t) (renameExpr b) bi
  | .letE n t v b nd => .letE n (renameExpr t) (renameExpr v) (renameExpr b) nd
  | .mdata d b => .mdata d (renameExpr b)
  | .proj n i b => .proj (rename n) i (renameExpr b)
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
  a.map fun r => {r with ctor := rename r.ctor, rhs := renameExpr r.rhs}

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
  | .axiomInfo x,.axiomInfo y => x.isUnsafe == y.isUnsafe
  | .quotInfo x,.quotInfo y => match x.kind,y.kind with
    | .type,.type | .ctor,.ctor | .lift,.lift | .ind,.ind => true
    | _,_ => false
  | _,_ => false

def owned (env : Environment) (modules : Array Name) : Array Name :=
  (env.constants.toList.filterMap fun (n,_) => do
    let idx ← env.getModuleIdxFor? n
    if modules.contains env.header.moduleNames[idx]! then some n else none).toArray.qsort Name.lt


def owner (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i]!).getD Name.anonymous
run_cmd do
  let oldPath ← IO.FS.readFile "OLD_LEAN_PATH"
  let newPath ← IO.FS.readFile "NEW_LEAN_PATH"
  let initial ← liftIO searchPathRef.get
  liftIO <| searchPathRef.set ((oldPath.trimAscii.toString.splitOn ":").map System.FilePath.mk ++ initial)
  let old ← liftIO <| importModules #[{module := `NativeQuadranceMeaning}] {} 0
  liftIO <| searchPathRef.set ((newPath.trimAscii.toString.splitOn ":").map System.FilePath.mk ++ initial)
  let new ← liftIO <| importModules #[{module := `Concise}] {} 0
  liftIO <| searchPathRef.set initial
  let mut rows : Array Json := #[]
  for n in #[`Concise.NativeGeometrySemantics.evalTerm.eq_def, `Concise.NativeGeometrySemantics.evalFormula.eq_def] do
    let some a := old.find? n | throwError "Missing old"
    let some b := new.find? n | throwError "Missing new"
    let some av := a.value? (allowOpaque := true) | throwError "No oldbody"
    let some bv := b.value? (allowOpaque := true) | throwError "No newbody"
    rows := rows.push <| Json.mkObj [("name",toJson n.toString),
      ("old_body",toJson (toString av)),("new_body",toJson (toString bv)),
      ("old_raw",toJson (reprStr av)),("new_raw",toJson (reprStr bv)),
      ("old_refs",toJson (av.getUsedConstants.map Name.toString)),
      ("new_refs",toJson (bv.getUsedConstants.map Name.toString))]
  IO.FS.writeFile "generated-body-diagnostic.json" (Json.arr rows).pretty
end NativeCanonicalPreservation

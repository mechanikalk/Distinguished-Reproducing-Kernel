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
def relocateBinder : Name → Name
  | .str p "NativeGeometryMeaning" => .str (.str (relocateBinder p) "Concise") "NativeGeometryMeaning"
  | .str p s => .str (relocateBinder p) s
  | .num p i => .num (relocateBinder p) i
  | .anonymous => .anonymous

def relocateSplitter (n : Name) : Name :=
  let n := rename n
  if n == (Name.str (Name.str (Name.str (Name.str (Name.str (Name.num (Name.str (Name.str (Name.str Name.anonymous "_private") "Concise") "NativeGeometrySemantics") 0) "Concise") "NativeGeometrySemantics") "evalTerm") "match_1") "splitter") then
    (Name.str (Name.str (Name.str (Name.str (Name.str (Name.num (Name.str (Name.str (Name.str Name.anonymous "_private") "Concise") "NativeGeometryInterpretation") 0) "Concise") "NativeGeometrySemantics") "evalTerm") "match_1") "splitter")
  else if n == (Name.str (Name.str (Name.str (Name.str (Name.str (Name.num (Name.str (Name.str (Name.str Name.anonymous "_private") "Concise") "NativeQuadranceMeaning") 0) "Concise") "NativeGeometrySemantics") "evalFormula") "match_1") "splitter") then
    (Name.str (Name.str (Name.str (Name.str (Name.str (Name.num (Name.str (Name.str (Name.str Name.anonymous "_private") "Concise") "NativeGeometryInterpretation") 0) "Concise") "NativeGeometrySemantics") "evalFormula") "match_1") "splitter")
  else n

partial def generatedRename : Expr → Expr
  | .const n us => .const (relocateSplitter n) us
  | .app f a => .app (generatedRename f) (generatedRename a)
  | .lam n t b bi => .lam (relocateBinder n) (generatedRename t) (generatedRename b) bi
  | .forallE n t b bi => .forallE (relocateBinder n) (generatedRename t) (generatedRename b) bi
  | .letE n t v b nd => .letE (relocateBinder n) (generatedRename t) (generatedRename v) (generatedRename b) nd
  | .mdata d b => .mdata d (generatedRename b)
  | .proj n i b => .proj (relocateSplitter n) i (generatedRename b)
  | other => other
run_cmd do
  let oldPath ← IO.FS.readFile "OLD_LEAN_PATH"
  let newPath ← IO.FS.readFile "NEW_LEAN_PATH"
  let initial ← liftIO searchPathRef.get
  liftIO <| searchPathRef.set ((oldPath.trimAscii.toString.splitOn ":").map System.FilePath.mk ++ initial)
  let old ← liftIO <| importModules #[{module := `NativeGeometryCarried}] {} 0
  liftIO <| searchPathRef.set ((newPath.trimAscii.toString.splitOn ":").map System.FilePath.mk ++ initial)
  let new ← liftIO <| importModules #[{module := `Concise}] {} 0
  liftIO <| searchPathRef.set initial
  let mut rows : Array Json := #[]
  for n in #[`Concise.NativeGeometrySemantics.evalTerm.eq_def, `Concise.NativeGeometrySemantics.evalFormula.eq_def] do
    let some a := old.find? n | throwError "Missing old"
    let some b := new.find? n | throwError "Missing new"
    let some av := a.value? (allowOpaque := true) | throwError "No oldbody"
    let some bv := b.value? (allowOpaque := true) | throwError "No newbody"
    let bodyEq := generatedRename av == bv
    let typeEq := a.type == b.type
    let metadata := metadataEq a b
    let universeEq := a.levelParams == b.levelParams
    let refsOld := av.getUsedConstants
    let refsNew := bv.getUsedConstants
    let transformedRefs := (refsOld.map relocateSplitter).qsort Name.lt
    let refsEq := transformedRefs == refsNew.qsort Name.lt
    let mut splitterRows : Array Json := #[]
    for dep in refsOld do
      if !(dep.toString.endsWith ".splitter") then continue
      let target := relocateSplitter dep
      let some sa := old.find? dep | throwError "Missing old splitter"
      let some sb := new.find? target | throwError "Missing new splitter"
      let st := sa.type == sb.type
      let sv := (sa.value? (allowOpaque := true)).map generatedRename == sb.value? (allowOpaque := true)
      let sm := metadataEq sa sb
      let su := sa.levelParams == sb.levelParams
      let sk := kind sa == kind sb
      -- Mutual singleton metadata names differ for the explicitly selected splitter owner.
      let saAll := match sa with | .thmInfo v => v.all.map relocateSplitter | _ => []
      let sbAll := match sb with | .thmInfo v => v.all | _ => []
      let smExplicit := saAll == sbAll && kind sa == "theorem" && kind sb == "theorem"
      splitterRows := splitterRows.push <| Json.mkObj [("old",toJson dep.toString),("new",toJson target.toString),
        ("raw_type_equal",toJson st),("scoped_body_equal",toJson sv),
        ("ordinary_private_metadata_equal",toJson sm),("explicit_splitter_metadata_equal",toJson smExplicit),
        ("universes_equal",toJson su),("kind_equal",toJson sk)]
      unless st && sv && su && sk && smExplicit do throwError "Splitter differs beyond scoped relocation {dep}"
    unless typeEq && bodyEq && metadata && universeEq && refsEq && kind a == kind b do
      throwError "Generated difference exceeds explicit transformations {n} body={bodyEq} refs={refsEq}"
    rows := rows.push <| Json.mkObj [("name",toJson n.toString),("old_owner",toJson (owner old n).toString),
      ("canonical_owner",toJson (owner new n).toString),("raw_type_equal",toJson typeEq),
      ("raw_body_equal",toJson (av == bv)),("ordinary_private_rename_body_equal",toJson (renameExpr av == bv)),
      ("scoped_generated_relocation_body_equal",toJson bodyEq),("universes_equal",toJson universeEq),
      ("metadata_equal",toJson metadata),("kind_equal",toJson (kind a == kind b)),
      ("old_body",toJson (reprStr av)),("canonical_body",toJson (reprStr bv)),
      ("exact_transformed_reference_set_equal",toJson refsEq),
      ("old_refs",toJson (refsOld.map Name.toString)),("canonical_refs",toJson (refsNew.map Name.toString)),
      ("splitter_comparison",Json.arr splitterRows)]
  IO.FS.writeFile "membership-generated-comparison.json" (Json.pretty <| Json.mkObj [("status",toJson "passed"),("rows",Json.arr rows),
    ("scope",toJson "Exactly2 new compiler-generated eq_def proofs; only NativeGeometryMeaning module components in binder hygiene names and2 explicit generated splitter owner selections are transformed. Numeric Name components, Expr metadata and all other proof structure retained. Raw body equality is false and is not claimed.")])
end NativeCanonicalPreservation

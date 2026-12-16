from pathlib import Path
import json,shutil,hashlib
R=Path(__file__).resolve().parents[3];Q=R/'verification/work-native-datum-clauses';D=Q/'canonical-preservation';D.mkdir(exist_ok=True)
F=D/'frozen-main130';F.mkdir(exist_ok=True);B=R/'.lake/build/lib/lean'
paths=[B/'Concise.olean',*sorted((B/'Concise').rglob('*.olean*'))]
for p in paths:
 t=F/p.relative_to(B);t.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,t)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
(D/'frozen-main130-manifest.json').write_text(json.dumps({'files':{str(p.relative_to(F)):sha(p) for p in F.rglob('*') if p.is_file()},'origins':{str(p.relative_to(B)):str(p.relative_to(R)) for p in paths}},indent=2)+'\n')
canon=(Q/'CANONICAL_LEAN_PATH').read_text().strip();proto=(Q/'LEAN_PATH').read_text().strip()
(D/'NEW_LEAN_PATH').write_text(canon+'\n');(D/'OLD_LEAN_PATH').write_text(proto+'\n');(D/'MAIN_LEAN_PATH').write_text(str(F)+':'+canon.split(':',1)[1]+'\n')
mods=json.loads((Q/'canonical-source-cohort.json').read_text())['new_modules'];stems=[m.split('.')[-1] for m in mods]
old=(R/'verification/work-calibration-bisector/direct-scope/CanonicalPreservation.lean').read_text();part=old[old.index('def kind :'):old.index('run_cmd do')]
part=part.replace('normalize','renameExpr').replace('  | _,_ => kind a == kind b','''  | .axiomInfo x,.axiomInfo y => x.isUnsafe == y.isUnsafe
  | .quotInfo x,.quotInfo y => match x.kind,y.kind with
    | .type,.type | .ctor,.ctor | .lift,.lift | .ind,.ind => true
    | _,_ => false
  | _,_ => false''')
head='''import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Lean Elab Command
namespace NativeCanonicalPreservation
'''
head+='def stems : Array String := #['+','.join(json.dumps(x) for x in stems)+']\n'
head+='''def rename : Name → Name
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
'''+part+'''
def owner (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i]!).getD Name.anonymous
'''
(D/'support.txt').write_text(head)
branches=[('ideal','NativeIdealSemantics',['NativeIdealCore','NativeIdealSemantics'],33),('unique-core','NativeUniquePairCore',['NativeUniquePairCore'],52),('unique-semantics','NativeUniquePairSemantics',['NativeUniquePairSemantics'],54),('codecs','NativeUniquePairCodecs',['NativeUniquePairCodecs'],82),('root','NativeCompanionMembership',['NativeCompanionCore','NativeCompanionMeaning','NativeUniquePairInterpretation','NativeUniquePairMembership','NativeCompanionMembership'],106),('old-main','Concise',[],5192)]
co=json.loads((Q/'canonical-source-cohort.json').read_text());oldmods=[p.removesuffix('.lean').replace('/','.') for p in co['sources'] if p=='Concise.lean' or p.startswith('Concise/') and p.removesuffix('.lean').replace('/','.') not in mods]
for label,imp,own,count in branches:
 main=label=='old-main';own=oldmods if main else own
 params='def selected : Array Name := #['+','.join('`'+x for x in own)+']\n'
 body='''run_cmd do
  let oldPath ← IO.FS.readFile "OLDPATH"
  let newPath ← IO.FS.readFile "NEW_LEAN_PATH"
  let initial ← liftIO searchPathRef.get
  liftIO <| searchPathRef.set ((oldPath.trimAscii.toString.splitOn ":").map System.FilePath.mk ++ initial)
  let old ← liftIO <| importModules #[{module := `IMPORT}] {} 0
  liftIO <| searchPathRef.set ((newPath.trimAscii.toString.splitOn ":").map System.FilePath.mk ++ initial)
  let new ← liftIO <| importModules #[{module := `Concise}] {} 0
  liftIO <| searchPathRef.set initial
  let before := owned old selected
  unless before.size == COUNT do throwError "Wrong source ownership census {before.size}"
  let mut rows : Array Json := #[]
  let mut passed := true
  for n in before do
    let nn := rename n
    let some a := old.find? n | throwError "Missing old {n}"
    let some b := new.find? nn | throwError "Missing new {nn}"
    let rawType := a.type == b.type
    let rawBody := a.value? (allowOpaque := true) == b.value? (allowOpaque := true)
    let teq := rawType || renameExpr a.type == b.type
    let veq := rawBody || (a.value? (allowOpaque := true)).map renameExpr == b.value? (allowOpaque := true)
    let ueq := a.levelParams == b.levelParams
    let keq := kind a == kind b
    let meq := metadataEq a b
    let oldOwner := owner old n
    let expectedOwner := EXPECTEDOWNER
    let ownerEq := owner new nn == expectedOwner
    let ok := teq && veq && ueq && keq && meq && OWNERGUARD
    if !ok then passed := false
    rows := rows.push <| Json.mkObj [("old_name",toJson n.toString),("name",toJson nn.toString),
      ("old_owner",toJson oldOwner.toString),("canonical_owner",toJson (owner new nn).toString),
      ("owner_matches_branch",toJson ownerEq),("kind",toJson (kind a)),("kind_equal",toJson keq),
      ("raw_type_equal",toJson rawType),("raw_body_equal",toJson rawBody),
      ("private_rename_type_equal",toJson teq),("private_rename_body_equal",toJson veq),
      ("universes_equal",toJson ueq),("metadata_and_recursor_rules_equal",toJson meq),("passed",toJson ok)]
  IO.FS.writeFile "OUTPUT" (Json.pretty <| Json.mkObj [
    ("status",toJson (if passed then "passed" else "failed")),("variant_rows",toJson rows.size),
    ("comparison",toJson "Exact raw expression equality, or only structural private module prefix relocation. Binder names, Expr metadata, universe parameters, safety, mutual blocks and recursor rules retained. Branch owner differences recorded separately for shared lazy generated equations."),
    ("rows",toJson rows)])
  unless passed do throwError "Expression preservation failed"
end NativeCanonicalPreservation
'''
 body=body.replace('OLDPATH','MAIN_LEAN_PATH' if main else 'OLD_LEAN_PATH').replace('IMPORT',imp).replace('COUNT',str(count)).replace('OUTPUT',label+'-comparison.json').replace('EXPECTEDOWNER','oldOwner' if main else '(`Concise).append oldOwner').replace('OWNERGUARD','ownerEq && rawType && rawBody' if main else 'true')
 (D/(label+'-Compare.lean')).write_text(head+params+body)
print(D,len(paths),len(oldmods))

from pathlib import Path
import hashlib,json,re,shutil
D=Path(__file__).resolve().parent;Y=D.parent;R=Y.parents[1];P=Y/'checkpoint';C=Y/'canonical-candidate';F=R/'verification/native-datum-clauses-canonical-checkpoint/candidate';B=R/'.lake/build/lib/lean';M=D/'frozen-main140';M.mkdir(exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();read=lambda p:json.loads(p.read_text())
co=read(Y/'canonical-source-cohort.json');mods=co['new_modules'];stems=[m.removeprefix('Concise.') for m in mods]
oldmods=[p.removesuffix('.lean').replace('/','.') for p in co['sources'] if p.removesuffix('.lean').replace('/','.') not in mods]
assert len(oldmods)==140
artifacts=[]
for m in oldmods:
 for p in B.joinpath(*m.split('.')).parent.glob(m.split('.')[-1]+'.olean*'):
  q=M/p.relative_to(B);q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q);assert sha(p)==sha(q);artifacts.append(p)
(D/'frozen-main140-manifest.json').write_text(json.dumps({'files':{str(p.relative_to(M)):sha(p) for p in M.rglob('*') if p.is_file()},'origins':{str(p.relative_to(B)):str(p.relative_to(R)) for p in artifacts}},indent=2)+'\n')
external=[p for p in (Y/'CANONICAL_LEAN_PATH').read_text().strip().split(':') if not Path(p).is_relative_to(R/'verification')]
for name,pre in [('NEW',[C]),('OLD',[P/'candidate',F]),('MAIN',[M])]:
 (D/(name+'_LEAN_PATH')).write_text(':'.join(map(str,[*pre,*external]))+'\n')
head=(R/'verification/work-native-datum-clauses/canonical-preservation/support.txt').read_text();head=re.sub(r'def stems : Array String := .*', 'def stems : Array String := #['+','.join(json.dumps(s) for s in stems)+']',head)
(D/'support.txt').write_text(head)
for label,main,selected,count in [('old-main',True,oldmods,5519),('prototype',False,stems,409)]:
 imports=['Concise'] if main else stems
 params='def selected : Array Name := #['+','.join('`'+m for m in selected)+']\n'
 body='''run_cmd do
  unless Lean.versionString == "4.29.1" && Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do throwError "Toolchain mismatch"
  let oldPath ← IO.FS.readFile "OLDPATH"
  let newPath ← IO.FS.readFile "NEW_LEAN_PATH"
  let initial ← liftIO searchPathRef.get
  liftIO <| searchPathRef.set ((oldPath.trimAscii.toString.splitOn ":").map System.FilePath.mk)
  let old ← liftIO <| importModules #[IMPORTS] {} 0
  liftIO <| searchPathRef.set ((newPath.trimAscii.toString.splitOn ":").map System.FilePath.mk)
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
    let ok := teq && veq && ueq && keq && meq && ownerEq && RAWGUARD
    if !ok then passed := false
    rows := rows.push <| Json.mkObj [("old_name",toJson n.toString),("name",toJson nn.toString),
      ("old_owner",toJson oldOwner.toString),("canonical_owner",toJson (owner new nn).toString),
      ("owner_matches_branch",toJson ownerEq),("kind",toJson (kind a)),("kind_equal",toJson keq),
      ("raw_type_equal",toJson rawType),("raw_body_equal",toJson rawBody),
      ("private_rename_type_equal",toJson teq),("private_rename_body_equal",toJson veq),
      ("universes_equal",toJson ueq),("metadata_and_recursor_rules_equal",toJson meq),("passed",toJson ok)]
  IO.FS.writeFile "OUTPUT" (Json.pretty <| Json.mkObj [
    ("status",toJson (if passed then "passed" else "failed")),("variant_rows",toJson rows.size),
    ("comparison",toJson "Exact raw expression equality, or only structural private module prefix relocation. Binder names, Expr metadata, universe parameters, safety, mutual blocks and recursor rules retained. Actual main140 requires raw equality and exact ownership."),
    ("rows",toJson rows)])
  unless passed do throwError "Expression preservation failed"
end NativeCanonicalPreservation
'''
 body=body.replace('OLDPATH','MAIN_LEAN_PATH' if main else 'OLD_LEAN_PATH').replace('IMPORTS',','.join('{module := `'+m+'}' for m in imports)).replace('COUNT',str(count)).replace('EXPECTEDOWNER','oldOwner' if main else '(`Concise).append oldOwner').replace('RAWGUARD','rawType && rawBody' if main else 'true').replace('OUTPUT',label+'-comparison.json')
 (D/(label+'-Compare.lean')).write_text(head+params+body)
print('prepared',len(artifacts),'bound old files')

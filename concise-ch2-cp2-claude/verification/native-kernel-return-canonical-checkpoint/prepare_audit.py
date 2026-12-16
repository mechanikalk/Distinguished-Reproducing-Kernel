from pathlib import Path
import json,re
D=Path(__file__).resolve().parent;Y=D.parent;R=Y.parents[1];P=Y/'checkpoint';E=P/'evidence/audit'
co=json.loads((Y/'canonical-source-cohort.json').read_text());mods=co['new_modules'];stems=[s.removeprefix('Concise.') for s in mods]
def rename(s):
 for m in stems:
  if s.startswith('_private.'+m+'.'):return '_private.Concise.'+s[len('_private.'):]
 return s
expected=[{'name':rename(r['name']),'module':'Concise.'+r['module'],'kind':r['kind']} for r in json.loads((E/'compiled-inventory.json').read_text())]
assert len(expected)==409
shared_names={'Concise.NativeGeometrySemantics.ContextHolds.eq_1','Concise.NativeIdealSemantics.EqHolds.eq_1'}
expected=[r for r in expected if r['name'] not in shared_names]
assert len(expected)==407
(D/'expected-inventory.json').write_text(json.dumps(expected,indent=2)+'\n')
s=(E/'Audit.lean').read_text();s=re.sub(r'^import Native\w+\n','',s,flags=re.M);s='import Concise\n'+s
s=s.replace(str(Y/'audit'),str(D))
for m in sorted(stems,key=len,reverse=True):s=s.replace('`'+m+',','`Concise.'+m+',').replace('`'+m+']','`Concise.'+m+']')
s=s.replace('  let mut owned : Array Name := #[]','''  let conciseModule (m : Name) := m.toString == "Concise" || m.toString.startsWith "Concise."
  let localModule (m : Name) := conciseModule m || m.toString == "Drk" || m.toString.startsWith "Drk."
  let mut allOwned : Array Json := #[]
  let mut localRows : Array Json := #[]
  let mut namespaceTheorems : Nat := 0
  let mut ownedTheorems : Nat := 0
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let moduleName := env.header.moduleNames[idx]!
    let k := (direct env n).kind
    if k == "theorem" && n.toString.startsWith "Concise." then namespaceTheorems := namespaceTheorems + 1
    if conciseModule moduleName then
      allOwned := allOwned.push <| Json.mkObj [("name",toJson n.toString),("module",toJson moduleName.toString),("kind",toJson k)]
      if k == "theorem" then ownedTheorems := ownedTheorems + 1
    unless localModule moduleName do continue
    let deps (e : Expr) := e.getUsedConstants.filterMap fun dep => do
      let i ← env.getModuleIdxFor? dep
      if localModule env.header.moduleNames[i]! then some dep.toString else none
    let body := info.value? (allowOpaque := true)
    let bodyDeps := match body with | some e => deps e | none => #[]
    localRows := localRows.push <| Json.mkObj [("name",toJson n.toString),("module",toJson moduleName.toString),
      ("kind",toJson k),("body_available",toJson body.isSome),("type_references",toJson (deps info.type)),("body_references",toJson bodyDeps)]
  let mut owned : Array Name := #[]''')
needle='  let graph := buildGraph env owned'
replacement='''  IO.FS.writeFile (directory / "all-owned-inventory.json") (Json.arr allOwned).pretty
  IO.FS.writeFile (directory / "local-references-raw.json") (Json.arr localRows).pretty
  let conciseModules := env.header.moduleNames.filter conciseModule
  IO.FS.writeFile (directory / "census.json") (Json.pretty <| Json.mkObj [
    ("concise_modules",toJson conciseModules.size),("owned_declarations",toJson allOwned.size),
    ("owned_theorems",toJson ownedTheorems),("namespace_theorems",toJson namespaceTheorems),
    ("local_graph_rows",toJson localRows.size),("fresh_axiom_queries_planned",toJson owned.size),
    ("full_main_axiom_audit_claimed",toJson false)])
  unless conciseModules.size == 155 do throwError "Wrong module census {conciseModules.size}"
  let expected : Array (String × String × String) := #[EXPECTED]
  unless owned.size == expected.size && expected.all (fun r => owned.any (fun n => n.toString == r.1)) do
    throwError "Actual new-owned census differs from prototype: {owned.size}"
  for n in owned do
    let some idx := env.getModuleIdxFor? n | throwError "Missing owner {n}"
    unless expected.any (fun (name,m,k) => name == n.toString && m == env.header.moduleNames[idx]!.toString && k == (direct env n).kind) do
      throwError "Owner/kind mismatch {n}"
  let graph := buildGraph env owned'''
replacement=replacement.replace('EXPECTED',',\n'.join('('+','.join(json.dumps(r[k]) for k in ['name','module','kind'])+')' for r in expected))
s=s.replace(needle,replacement)
s=re.sub(r'  let expected : Array \(String × String × String\) := #\[.*?\]\n  unless owned.size', '''  let .ok expectedJson := Json.parse (← IO.FS.readFile (directory / "expected-inventory.json")) | throwError "Bad expected JSON"
  let .ok expectedRows := expectedJson.getArr? | throwError "Bad expected array"
  let expected : Array (String × String × String) ← expectedRows.mapM fun row => do
    let .ok n := row.getObjValAs? String "name" | throwError "Bad expected name"
    let .ok m := row.getObjValAs? String "module" | throwError "Bad expected module"
    let .ok k := row.getObjValAs? String "kind" | throwError "Bad expected kind"
    return (n,m,k)
  unless owned.size''',s,flags=re.S)
s=s.replace('  let graph := buildGraph env owned','''  let shared : Array Name := #[`Concise.NativeGeometrySemantics.ContextHolds.eq_1, `Concise.NativeIdealSemantics.EqHolds.eq_1]
  for n in shared do
    let some idx := env.getModuleIdxFor? n | throwError "Missing shared old owner {n}"
    unless env.header.moduleNames[idx]! == `Concise.NativeCompanionMeaning && (direct env n).kind == "theorem" do
      throwError "Shared old owner changed {n}"
  let graph := buildGraph env (owned ++ shared)''')
s=s.replace('  let mut rows : Array Json := #[]\n  for name in owned do','  let mut rows : Array Json := #[]\n  let mut sharedRows : Array Json := #[]\n  for name in owned ++ shared do')
s=s.replace('    rows := rows.push <| Json.mkObj','    let row := Json.mkObj')
s=s.replace('    IO.FS.writeFile (directory / "owned-progress.json") (Json.arr rows).pretty','''    if modules.contains module then rows := rows.push row else sharedRows := sharedRows.push row
    IO.FS.writeFile (directory / "owned-progress.json") (Json.arr (rows ++ sharedRows)).pretty
  unless rows.size == 407 && sharedRows.size == 2 do throwError "Wrong query partition"
  IO.FS.writeFile (directory / "shared-owned-axioms.json") (Json.pretty <| Json.mkObj [
    ("status",toJson "passed"),("owned_count",toJson sharedRows.size),("rows",Json.arr sharedRows),
    ("scope",toJson "Two existing main140 generated equations also present in the combined prototype, queried freshly without counting them as new owners.")])''')
(D/'Audit.lean').write_text(s)
print('prepared',len(expected))

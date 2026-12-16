from pathlib import Path
import json,re
T=Path(__file__).resolve().parent;R=T.parents[1];D=T/'canonical-audit';D.mkdir(exist_ok=True);P=R/'verification/work-native-finite-expansions/checkpoint';F=R/'verification/native-kernel-return-canonical-checkpoint';E=P/'evidence/audit'
co=json.loads((T/'canonical-source-cohort.json').read_text());mods=co['new_modules'];stems=[m.removeprefix('Concise.') for m in mods]
def rename(n):
 for m in stems:
  if n.startswith('_private.'+m+'.'):return '_private.Concise.'+n[len('_private.'):]
 return n
expected=[{'name':rename(r['name']),'module':'Concise.'+r['module'],'kind':r['kind']} for r in json.loads((E/'compiled-inventory.json').read_text())];assert len(expected)==193
(D/'expected-inventory.json').write_text(json.dumps(expected,indent=2)+'\n')
(D/'baseline-owned-inventory.json').write_bytes((F/'all-owned-inventory.json').read_bytes())
s=(E/'Audit.lean').read_text();s=re.sub(r'^import Native\w+\n','',s,flags=re.M);s='import Concise\n'+s
s=s.replace(str(R/'verification/work-native-finite-expansions/audit'),str(D))
for m in sorted(stems,key=len,reverse=True):s=s.replace('`'+m+',','`Concise.'+m+',').replace('`'+m+']','`Concise.'+m+']')
head='''  let conciseModule (m : Name) := m.toString == "Concise" || m.toString.startsWith "Concise."
  let localModule (m : Name) := conciseModule m || m.toString == "Drk" || m.toString.startsWith "Drk."
  let mut allOwned : Array Json := #[]
  let mut localRows : Array Json := #[]
  let mut namespaceTheorems := 0
  let mut ownedTheorems := 0
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx]!
    let k := (direct env n).kind
    if k == "theorem" && n.toString.startsWith "Concise." then namespaceTheorems := namespaceTheorems + 1
    if conciseModule m then
      allOwned := allOwned.push <| Json.mkObj [("name",toJson n.toString),("module",toJson m.toString),("kind",toJson k)]
      if k == "theorem" then ownedTheorems := ownedTheorems + 1
    unless localModule m do continue
    let deps (e : Expr) := e.getUsedConstants.filterMap fun dep => do
      let i ← env.getModuleIdxFor? dep
      if localModule env.header.moduleNames[i]! then some dep.toString else none
    let body := info.value? (allowOpaque := true)
    let bodyDeps := match body with | some e => deps e | none => #[]
    localRows := localRows.push <| Json.mkObj [("name",toJson n.toString),("module",toJson m.toString),
      ("kind",toJson k),("body_available",toJson body.isSome),("type_references",toJson (deps info.type)),("body_references",toJson bodyDeps)]
  IO.FS.writeFile (directory / "all-owned-inventory.json") (Json.arr allOwned).pretty
  IO.FS.writeFile (directory / "local-references-raw.json") (Json.arr localRows).pretty
'''
s=s.replace('  let mut owned : Array Name := #[]',head+'  let mut owned : Array Name := #[]')
insert='''  let readInventory (path : System.FilePath) : CommandElabM (Array (String × String × String)) := do
    let .ok j := Json.parse (← IO.FS.readFile path) | throwError "Bad inventory JSON"
    let .ok a := j.getArr? | throwError "Bad inventory array"
    a.mapM fun row => do
      let .ok n := row.getObjValAs? String "name" | throwError "Bad name"
      let .ok m := row.getObjValAs? String "module" | throwError "Bad module"
      let .ok k := row.getObjValAs? String "kind" | throwError "Bad kind"
      return (n,m,k)
  let expected ← readInventory (directory / "expected-inventory.json")
  let baseline ← readInventory (directory / "baseline-owned-inventory.json")
  unless expected.size == 193 && baseline.size == 5926 do throwError "Wrong bound inventory"
  let mut shared : Array Name := #[]
  let mut sharedInventory : Array Json := #[]
  for (textName, expectedOwner, expectedKind) in expected do
    let some (name, _) := env.constants.toList.find? (fun (n,_) => n.toString == textName) | throwError "Missing prototype name {textName}"
    let some idx := env.getModuleIdxFor? name | throwError "Missing actual owner {name}"
    let actualOwner := env.header.moduleNames[idx]!.toString
    unless (direct env name).kind == expectedKind do throwError "Kind changed {name}"
    if actualOwner != expectedOwner then
      unless baseline.any (fun (n,m,k) => n == textName && m == actualOwner && k == expectedKind) do
        throwError "Unclassified ownership change {name}"
      shared := shared.push name
      sharedInventory := sharedInventory.push <| Json.mkObj [("name",toJson textName),("module",toJson actualOwner),("kind",toJson expectedKind),("prototype_canonical_owner",toJson expectedOwner)]
    else
      unless owned.contains name do throwError "Expected new owner absent {name}"
  unless owned.size + shared.size == expected.size && owned.all (fun n => expected.any (fun (x,_,_) => x == n.toString)) do
    throwError "Unexpected new ownership census {owned.size} plus {shared.size} shared"
  let conciseModules := env.header.moduleNames.filter conciseModule
  unless conciseModules.size == 166 do throwError "Wrong module census"
  IO.FS.writeFile (directory / "shared-prototype-inventory.json") (Json.arr sharedInventory).pretty
  IO.FS.writeFile (directory / "census.json") (Json.pretty <| Json.mkObj [
    ("concise_modules",toJson conciseModules.size),("owned_declarations",toJson allOwned.size),
    ("owned_theorems",toJson ownedTheorems),("namespace_theorems",toJson namespaceTheorems),
    ("local_graph_rows",toJson localRows.size),("new_owned_declarations",toJson owned.size),
    ("shared_prototype_declarations",toJson shared.size),("fresh_axiom_queries_planned",toJson (owned.size+shared.size)),
    ("full_main_axiom_audit_claimed",toJson false)])
  let queried := owned ++ shared
  let graph := buildGraph env queried'''
s=s.replace('  let graph := buildGraph env owned',insert)
s=s.replace('  let mut rows : Array Json := #[]\n  for name in owned do','  let mut rows : Array Json := #[]\n  let mut sharedRows : Array Json := #[]\n  for name in queried do')
s=s.replace('    rows := rows.push <| Json.mkObj','    let row := Json.mkObj')
s=s.replace('    IO.FS.writeFile (directory / "owned-progress.json") (Json.arr rows).pretty','''    if modules.contains module then rows := rows.push row else sharedRows := sharedRows.push row
    IO.FS.writeFile (directory / "owned-progress.json") (Json.arr (rows ++ sharedRows)).pretty
  IO.FS.writeFile (directory / "shared-owned-axioms.json") (Json.pretty <| Json.mkObj [("status",toJson "passed"),("owned_count",toJson sharedRows.size),("rows",Json.arr sharedRows)])''')
(D/'Audit.lean').write_text(s)
print('prepared193 expected; ownership overlap classified dynamically against exact5926 frozen old names')

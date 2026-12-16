"""Derive and replay physically separate subsets of the complete proof file."""
from pathlib import Path
import argparse, gzip, hashlib, json, os, shutil, subprocess, sys, tempfile, zipfile
from replay import ROOT, NS, scopes, checked_input, sha, require, declarations

def root_names(key):
    if key == 'pure':
        return scopes()['pure']
    raise ValueError(key)

def quote(ns):
    return '['+', '.join(chr(96)+n for n in ns)+']'

def carve(key):
    return '''import Lean
open Lean
set_option maxRecDepth 16000
set_option maxHeartbeats 0
open Elab Command in
run_cmd do
  let (data, _) ← readModuleData "combined"
  let mut pool : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do pool := pool.insert c.name c
  let mut todo : List Name := '''+quote(root_names(key))+'''
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    unless seen.contains n do
      let some c := pool[n]? | throwError s!"Missing input {n}"
      seen := seen.insert n
      todo := c.getUsedConstantsAsSet.toList ++ todo
  let keys := seen.toList.toArray.qsort Name.lt
  let constants := keys.map fun n => pool[n]!
  let out : ModuleData := { isModule := false, imports := #[], constNames := keys, constants := constants, extraConstNames := #[], entries := #[] }
  saveModuleData "proofs" `Subset out
  IO.println s!"Extracted {constants.size} declarations"
'''

def program(key,expected):
    src=checked_input()
    literal=(ROOT/'prior/ReturnSingleInput.lean').read_text()
    out="import Lean\n"+literal[literal.index('namespace '):]+'\n'
    local=(ROOT/'prior/ReturnBareInput.lean').read_text()
    out+=local[local.index('namespace '):]+'\n'
    one=(ROOT/'prior/ReturnOneInput.lean').read_text()
    out+=one[one.index('namespace '):]+'\n'
    row=(ROOT/'ReturnRowInput.lean').read_text()
    out+=row[row.index('namespace '):]+'\n'
    out+=src[src.index('/-! Construct a new'):src.index('private def source?')]
    out+=src[src.index('private def forbidden ('):src.index('/- A module can occur')]
    forbidden=['Concise.Hamilton','Concise.ThirdLab','Concise.ThreeField']
    if key=='pure':
        forbidden+=['Nat','Bool']
    out+='''open Elab Command in
run_cmd do
  let (data, _) ← readModuleData "proofs"
  unless data.imports.isEmpty && data.entries.isEmpty && data.extraConstNames.isEmpty &&
      !data.isModule && data.constNames == data.constants.map ConstantInfo.name do
    throwError "Unexpected imports or side data"
  let mut input : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    let n := c.name
    if input.contains n || forbidden n || forbiddenDirect n ||
        ('''+quote(forbidden)+''').any (fun p => p.isPrefixOf (privateToUserName n)) ||
        c.isAxiom || c.isUnsafe || c.isPartial then throwError s!"Rejected declaration {n}"
    if let .quotInfo _ := c then throwError "Quotient primitive"
    input := input.insert n c
  let dn := `Concise.ContactInput.datum
  let some a := (← getEnv).checked.get.find? dn | throwError "Missing fresh input"
  let some b := input[dn]? | throwError "Missing stored input"
  unless a.type == b.type && a.levelParams == b.levelParams && a.value? true == b.value? true do
    throwError "The standalone datum changed"
  let squareName := `Concise.ContactInput.squares
  let some newBody := (← getEnv).checked.get.find? squareName | throwError "Missing local input"
  let some pastBody := input[squareName]? | throwError "Missing stored local input"
  unless newBody.type == pastBody.type && newBody.value? true == pastBody.value? true &&
      newBody.levelParams == pastBody.levelParams do throwError "Changed local input"
  let phaseName := `Concise.ContactInput.phase
  let some phaseBody := (← getEnv).checked.get.find? phaseName | throwError "Missing phase input"
  let some phaseStored := input[phaseName]? | throwError "Missing stored phase input"
  unless phaseBody.type == phaseStored.type && phaseBody.value? true == phaseStored.value? true &&
      phaseBody.levelParams == phaseStored.levelParams do throwError "Changed phase input"
  let rowsName := `Concise.ContactInput.rows
  let some rowsBody := (← getEnv).checked.get.find? rowsName | throwError "Missing rows input"
  let some rowsStored := input[rowsName]? | throwError "Missing stored rows input"
  unless rowsBody.type == rowsStored.type && rowsBody.value? true == rowsStored.value? true &&
      rowsBody.levelParams == rowsStored.levelParams do throwError "Changed rows input"
  for n in '''+quote(root_names(key))+''' do
    unless input.contains n do throwError s!"Missing root {n}"
'''
    out+=src[src.index('  let proofNames :='):src.index('  let mut entries := #[]')]
    out+=src[src.index('  let allProofs :='):src.index('  -- Check both original tables')]
    out+=f'''  unless input.size == {len(expected)} && allProofs == COUNT do
    throwError "Wrong scope"
  let mut entries := #[]
  for n in input.keys.toArray.qsort Name.lt do
    let c := input[n]!
    entries := entries.push (Json.arr #[toJson n.toString, toJson (kindOf c), named c.getUsedConstantsAsSet.toList])
  IO.FS.writeFile "entries.json" (Json.arr entries).compress
  IO.println s!"Replayed {{input.size}} declarations, {{allProofs}} theorems, {{generated.length}} additional recursors at trust level zero"
'''
    return out.replace('== COUNT', '== '+str(sum(k=='theorem' for n,k,d in expected)))

def execute(lean,env,path,code):
    p=subprocess.run([lean,'-DwarningAsError=true','-s','131072','--stdin'],input=code,
        capture_output=True,text=True,env=env,cwd=path)
    require(p.returncode==0 and not p.stderr,p.stderr[:1600]+p.stdout[:1600])
    print(p.stdout.strip(),flush=True)
    return p.stdout

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lean',default='lean')
    ap.add_argument('--save',action='store_true')
    args=ap.parse_args()
    env={k:v for k,v in os.environ.items() if k not in
         ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_PLUGIN_PATH','LEAN_PACKAGE_NAME')}
    prefix=subprocess.check_output([args.lean,'--print-prefix'],text=True,env=env,cwd=ROOT).strip()
    lean=str(Path(prefix)/'bin'/'lean')
    graph=json.load(gzip.open(ROOT/'audit.json.gz'))
    with tempfile.TemporaryDirectory() as d:
        folder=Path(d)
        with gzip.open(ROOT/'kernel-terms.gz') as src,(folder/'combined').open('wb') as dst:
            shutil.copyfileobj(src,dst)
        for key in ('pure',):
            print('Checking',key,flush=True)
            values=set(graph[key])
            expected=[[n,k,edges] for n,m,k,t,edges in graph['entries'] if n in values]
            checker=program(key,expected)
            execute(lean,env,folder,carve(key))
            with tempfile.TemporaryDirectory() as x:
                work=Path(x)
                shutil.move(str(folder/'proofs'),str(work/'proofs'))
                result=execute(lean,env,work,checker)
                require('Corrupted proof rejected' in result,'Missing negative control')
                require(json.loads((work/'entries.json').read_text())==expected,'Graph mismatch')
                for file,data in [(key+'-kernel.txt',checker),(key+'-kernel.log',result)]:
                    if args.save: (ROOT/file).write_text(data)
                    else: require((ROOT/file).read_text()==data,'Evidence mismatch '+file)
                if key=='pure' and args.save:
                    build_reduced(work,checker,result,expected)

def build_reduced(work,checker,result,expected):
    files={'Check.lean':checker.encode(), 'expected.log':result.encode(),
           'compiler.txt':(ROOT/'compiler.txt').read_bytes(),
           'run.py':(ROOT/'squares_runner.txt').read_bytes(),
           'README.md':(ROOT/'RowDatum.md').read_bytes(),
           'proofs.gz':gzip.compress((work/'proofs').read_bytes(),compresslevel=6,mtime=0),
           'edges.json.gz':gzip.compress(json.dumps(expected,separators=(',',':')).encode(),mtime=0)}
    d=json.load(gzip.open(ROOT/'audit.json.gz'))
    roots=set(scopes()['pure'])
    files['statements.txt']=''.join(n+'\n'+t+'\n\n' for n,m,k,t,e in d['entries'] if n in roots).encode()
    names={n for n,k,edges in expected}
    files['source/ReturnOneInput.lean']=(ROOT/'prior/ReturnOneInput.lean').read_bytes()
    files['source/ReturnBareInput.lean']=(ROOT/'prior/ReturnBareInput.lean').read_bytes()
    files['source/ReturnSingleInput.lean']=(ROOT/'prior/ReturnSingleInput.lean').read_bytes()
    for name,(module,kind) in declarations().items():
        if name in names:
            files['source/'+module+'.lean']=(ROOT/(module+'.lean')).read_bytes()
    files['SHA256SUMS']=''.join(hashlib.sha256(data).hexdigest()+'  '+name+'\n'
                               for name,data in files.items()).encode()
    path=ROOT/'RowDatum.zip'
    with zipfile.ZipFile(path,'w',compression=zipfile.ZIP_DEFLATED) as z:
        for name,data in files.items():
            z.writestr(name,data)
    print('RowDatum.zip',sha(path),flush=True)

if __name__=='__main__':
    main()

"""Export an exact historical comparison, or replay it using stock Lean alone."""
import argparse, gzip, hashlib, json, os, re, shutil, subprocess, tempfile
from collections import Counter
from pathlib import Path
import sys
GUARD = [sys.executable, "-B", str(Path(__file__).resolve().parent.parent / "lean_guard.py")]

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
DEFAULT = '/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct/bin/lean'
CS = 'Concise.ConstructiveScope.'
JOINT = 'Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.'
PINS = {
    'scope.txt':'cd4afad5adf467625c5295358e3a59687e6c4251c22d48bd0835eb9c42766dfb',
    'checker.txt':'a1a16807f3860a65ffdd17c7ea914afc5a457e3ec084e7ff75f0803c15a87784',
    'targets.json':'a88827e89cdc5707a85f915be48764897ac0a2fc31de98e643696af8202f943d',
    'forbidden.txt':'48feff653cf899ee88f57e4e95bd6133026f4b8f981ad415f8875f0ef20a643e',
}
SOURCE_FILES = list(PINS) + ['../lean_guard.py','bridge.py','Bridge.lean','compiler.txt','export.txt','verify.txt']
RESULT_FILES = ['proofs.gz','audit.json.gz','theorems.tsv','dependencies.tsv','external.tsv','replay.log','axioms.log']

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def digest(path):
    with path.open('rb') as f:
        return hashlib.sha256(f.read()).hexdigest()

def data(x):
    return json.dumps(x,sort_keys=True,ensure_ascii=False,separators=(',',':')).encode()

def literal(ns):
    return '['+', '.join('`'+n for n in ns)+']'

def select(src,a,b):
    i=src.index(a)
    return src[i:src.index(b,i)]

def sources(demo):
    for n,h in PINS.items():
        require(digest(HERE/n)==h,'Changed archive '+n)
    frag=(HERE/('Demo.lean' if demo else 'Bridge.lean')).read_text()
    roots={CS+name:('definition' if k=='def' else k)
           for k,name in re.findall(r'^(def|theorem) (scBridge_\w+)',frag,re.M)}
    require(roots and 'theorem' in roots.values() and
            list(roots)==[CS+n for n in re.findall(r'^#print axioms (\w+)$',frag,re.M)],'Missing axiom check')
    require(not re.search(r'\b(sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|extern|import)\b',frag),'Bridge source')
    old=(HERE/'scope.txt').read_text()
    kernel=(HERE/'checker.txt').read_text()
    writer='import '+('TrackModels' if demo else 'ProbeModels')+'\n'
    writer+=old[:old.index('/-! Construct a new')]+frag+'\n'
    writer+=select(old,'/-! Construct a new','/- The elaborator')
    writer+=select(old,'private def kindOf','private def source?')
    writer+='''private def source? (env : Environment) (n : Name) : Option Name := do
  let some i := env.getModuleIdxFor? n |
    if ROOTS.any (fun t => t.isPrefixOf n) then some `LegacyBridge else some `ArchivedScope
  return env.header.moduleNames[i]!

'''.replace("ROOTS",literal(roots))
    writer+=select(old,'private def allowedEnergy','  let names : Array Name :=')
    writer+='  let names : Array Name := #'+literal(roots)+'\n'
    writer+=select(old,'  let mut targets := #[]','  unless proofs.size == 33')
    extras=[JOINT+p for p in ('au_register','rax_register','cf_register')]
    extras+=[CS+'scOne_complete',CS+'scOne_derivation']
    writer+='''  let (input, _) ← collectChecked env (names.toList ++ EXTRAS) blocked false
  if input.contains `Concise.ConstructiveScope.derivation || input.contains `Concise.ConstructiveScope.complete then
    throwError "Original proof reached"
  let keys := input.keys.toArray.qsort Name.lt
  let constants := keys.map fun n => input[n]!
  let mut entries := #[]
  for n in keys do
    let some m := source? env n | throwError "Unknown owner {n}"
    let c := input[n]!
    let sig ← liftTermElabM do
      withOptions (fun opt => opt.setBool `pp.proofs true) do
        return (← Meta.ppExpr c.type).pretty 110
    entries := entries.push (Json.arr #[toJson n.toString,toJson m.toString,toJson (kindOf c),toJson sig,
      named c.getUsedConstantsAsSet.toList])
  let some path ← IO.getEnv "BRIDGE_EXPORT" | throwError "Missing destination"
  let report := Json.mkObj [("entries", Json.arr entries), ("rows", Json.arr rows),
    ("targets", Json.arr targets)]
  IO.FS.writeFile (path ++ "/export.json") report.compress
  let packed : ModuleData := { isModule := false, imports := #[], constNames := keys,
                               constants := constants, extraConstNames := #[], entries := #[] }
  saveModuleData (path ++ "/proofs") `BridgeProofs packed
  IO.println s!"Saved {constants.size} declarations for independent replay"
'''.replace('EXTRAS',literal(extras))
    reader='import Lean\n'+select(kernel,'/-! Construct a new','private def forbidden (')
    reader+='''private def forbidden (n : Name) : Bool :=
  [`Concise.ConstructiveScope.derivation,`Concise.ConstructiveScope.complete,
   `sorryAx, `Classical.choice, `propext, `Quot.sound].contains n

'''
    reader+=select(kernel,'open Elab Command in\nrun_cmd do\n  let (data, _)','  let datumName :=').replace('14313','COUNT')
    reader+='''  let mut targets := #[]
  for (target, n) in [(`Concise.ConstructiveScope.complete, `Concise.ConstructiveScope.scOne_complete),
      (`Concise.ConstructiveScope.derivation, `Concise.ConstructiveScope.scOne_derivation)] do
    let some (.defnInfo v) := input[n]? | throwError "Missing statement {n}"
    unless v.levelParams.isEmpty && v.type == mkSort .zero do throwError "Changed kind {n}"
    targets := targets.push (toJson #[toJson target.toString,toJson n.toString,toJson (toString (repr v.value))])
'''
    reader+=select(kernel,'  let proofNames :=','  let some (.thmInfo original) :=')
    reader+='''  for control in CONTROLS do
    let some (.thmInfo original) := input[control]? | throwError "Missing control"
    let bad := Declaration.thmDecl {original with name := `BridgeChecked.bad, value := mkSort .zero}
    match checked.toKernelEnv.addDeclCore 0 bad none with
    | .ok _ => throwError "Invalid control passed"
    | .error _ => IO.println s!"Corrupted proof rejected at {control}"
'''.replace('CONTROLS',literal(n for n in roots if roots[n]=='theorem'))
    reader+=kernel[kernel.index('  -- Each checked theorem'):].replace('("entries", Json.arr entries)','("entries", Json.arr entries), ("targets", Json.arr targets)')
    return roots, writer, reader

def prepare(lean):
    env={k:v for k,v in os.environ.items() if k not in
         ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_PLUGIN_PATH','LEAN_PACKAGE_NAME')}
    env['LEAN_NUM_THREADS']='1'
    prefix=Path(subprocess.check_output(GUARD+[lean,'--print-prefix'],text=True,env=env,cwd=HERE).strip())
    exe=str(prefix/'bin/lean')
    compiler=subprocess.check_output(GUARD+[exe,'--version'],text=True,env=env,cwd=HERE)
    return exe,env,compiler

def execute(exe,env,src,work):
    result=subprocess.run(GUARD+[exe,'-DwarningAsError=true','-s','131072','--stdin'],cwd=work,
        input=src,env=env,capture_output=True,text=True)
    if result.returncode or result.stderr:
        print('\n'.join(l for l in result.stdout.splitlines() if 'does not depend on any axioms' not in l)[:5600])
        print(result.stderr[:1800])
        raise RuntimeError('Lean failed')
    return result.stdout

def export(cfg,writer,work):
    exe,env,compiler=cfg
    base=PARENT.parent.parent
    libs=[PARENT,Path(exe).parents[1]/'lib/lean',base/'.lake/build/lib/lean']
    libs.extend(d/'.lake/build/lib/lean' for d in sorted((base/'.lake/packages').iterdir())
                if (d/'.lake/build/lib/lean').is_dir())
    if (PARENT/'diagnostics/objects').is_dir():
        libs.append(PARENT/'diagnostics/objects')
    libs.append((PARENT/'lean_path.txt').read_text().strip())
    env=dict(env,LEAN_PATH=':'.join(map(str,libs)),BRIDGE_EXPORT=str(work))
    print('Elaborating the scope and geometry comparison',flush=True)
    out=execute(exe,env,writer,HERE)
    result=json.loads((work/'export.json').read_text())
    count=len(result['entries'])
    notes=[]
    for line in out.splitlines():
        if line.startswith("'"):
            require(line.endswith("' does not depend on any axioms"),line)
        elif line.strip():
            notes.append(line)
    require(notes[0]=='Checked exact historical types for derivation and complete' and
            notes[-1]==f'Saved {count} declarations for independent replay',notes)
    print(*notes,sep='\n',flush=True)
    return result,out

def rerun(cfg,reader,work,roots):
    exe,env,_=cfg
    print('Checking packed proofs with stock Lean in a fresh directory',flush=True)
    out=execute(exe,env,reader,work)
    report=json.loads((work/'report.json').read_text())
    n=len(report['members'])
    expected=[f'Corrupted proof rejected at {r}' for r in roots if roots[r]=='theorem']
    expected.extend([f'Verified {n} arbitrary recording chains under au_solution',
        f'Verified {n} arbitrary recording chains under rax_solution',
        f'Verified {n} paired memberships under rf_solution for all n and m'])
    require(out.strip().splitlines()==expected,'Incomplete kernel controls '+out[:900])
    print(out.strip().splitlines()[-1],flush=True)
    return report,out

def line(*xs):
    return '\t'.join(' '.join(item.split()) for item in xs)+'\n'

def validate(roots,audit):
    require(audit['trust']==0 and not audit['newly_proved'],'Unexpected trust or closure claim')
    require(audit['targets']==json.loads((HERE/'targets.json').read_text()),'Original type mismatch')
    by_name={n:(m,k,s,d) for n,m,k,s,d in audit['entries']}
    require(len(by_name)==len(audit['entries']),'Duplicate names')
    require(not any(n in by_name for n,_,_ in audit['targets']),'Legacy proof included')
    require([row['name'] for row in audit['rows']]==sorted(roots),'New statement inventory')
    for row in audit['rows']:
        n=row['name']
        require(row['kind']==roots[n] and row['axioms']==[] and
                by_name[n][:3]==('LegacyBridge',row['kind'],row['type']),n)
    proof_names={n for n,(m,k,s,d) in by_name.items() if k=='theorem'}
    require(proof_names==set(audit['members']) and len(proof_names)==len(audit['members']),'Membership coverage')
    require(not set(by_name)&set(audit['generated']),'Generated declaration overlap')
    require(all(not r['axioms'] and not r['type'].startswith('sorry') for r in audit['rows']),'Axiom dependency')
    index=line('name','kind','axioms','statement')
    for row in audit['rows']:
        index+=line(row['name'],row['kind'],'none',row['type'])
    table=[line('name','module','kind','statement','dependencies')]
    ext=table.copy()
    counts=Counter()
    forbidden=set((HERE/'forbidden.txt').read_text().split())
    for n,m,k,s,d in audit['entries']:
        require(not k in ('axiom','quotient') and m not in forbidden,n)
        require(all(u in by_name for u in d),n+' '+str([u for u in d if u not in by_name]))
        val=line(n,m,k,s,','.join(d))
        table.append(val)
        family=m.split('.')[0]
        if family in {'Batteries','Drk','Mathlib'}:
            ext.append(val)
            counts[family]+=1
    print(f"{len(roots)} roots, {len(by_name)} declarations, {len(audit['generated'])} additional recursors, {len(proof_names)} theorems")
    print('Historical dependencies',dict(counts))
    return {'theorems.tsv':index,'dependencies.tsv':''.join(table),'external.tsv':''.join(ext)}

def graph(audit):
    g={k:audit[k] for k in ('targets','members','trust','generated')}
    g['entries']=[[n,k,d] for n,m,k,s,d in audit['entries']]
    return g

def verify_hashes():
    paths=SOURCE_FILES+RESULT_FILES
    expected=''.join(f'{digest(HERE/path)}  {path}\n' for path in paths)
    require(expected==(HERE/'SHA256SUMS').read_text(),'File digest mismatch')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean',default=DEFAULT if Path(DEFAULT).exists() else 'lean')
    parser.add_argument('--build',action='store_true')
    parser.add_argument('--demo',action='store_true',help=argparse.SUPPRESS)
    parser.add_argument('--evidence',action='store_true',help='Check the saved inventory and hashes only')
    args=parser.parse_args()
    build=args.build or args.demo
    require(not (build and args.evidence),'Conflicting modes')
    if not build:
        verify_hashes()
    roots,writer,template=sources(args.demo)
    if not build:
        audit=json.load(gzip.open(HERE/'audit.json.gz'))
        reader=template.replace('COUNT',str(len(audit['entries'])))
        require((HERE/'export.txt').read_text()==writer and (HERE/'verify.txt').read_text()==reader,'Scripts changed')
        for n,content in validate(roots,audit).items():
            require((HERE/n).read_text()==content,'Changed index '+n)
        if args.evidence:
            print('Historical evidence verified')
            return
    cfg=prepare(args.lean)
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        if build:
            audit,log=export(cfg,writer,work)
            reader=template.replace('COUNT',str(len(audit['entries'])))
        else:
            require(cfg[-1]==(HERE/'compiler.txt').read_text(),'Compiler version differs')
            with gzip.open(HERE/'proofs.gz','rb') as f, (work/'proofs').open('wb') as w:
                shutil.copyfileobj(f,w)
        report,replay_log=rerun(cfg,reader,work,roots)
        if build:
            audit.update({k:report[k] for k in ('trust','generated','members')})
            audit['newly_proved']=[]
        require(graph(audit)==report,'Reconstructed graph differs')
        if build:
            files=validate(roots,audit)
            if not args.demo:
                files.update({'compiler.txt':cfg[-1], 'export.txt':writer,'verify.txt':reader,
                              'replay.log':replay_log,'axioms.log':log})
                for n,s in files.items():
                    (HERE/n).write_text(s)
                (HERE/'audit.json.gz').write_bytes(gzip.compress(data(audit),mtime=0))
                with (work/'proofs').open('rb') as f,(HERE/'proofs.gz').open('wb') as gz:
                    with gzip.GzipFile(filename='',fileobj=gz,mode='wb',compresslevel=6,mtime=0) as w:
                        shutil.copyfileobj(f,w)
                (HERE/'SHA256SUMS').write_text(''.join(f'{digest(HERE/n)}  {n}\n' for n in SOURCE_FILES+RESULT_FILES))
                verify_hashes()
        else:
            require((HERE/'replay.log').read_text()==replay_log,'Changed replay log')
    print('Historical targets and dependency graph matched at trust level zero.')

if __name__=='__main__':
    main()


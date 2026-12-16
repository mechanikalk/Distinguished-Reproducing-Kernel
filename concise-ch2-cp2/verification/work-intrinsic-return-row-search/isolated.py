"""Check the proof terms with the stock Lean toolchain and no project modules."""
import argparse, gzip, json, os, shutil, subprocess, tempfile
from pathlib import Path
import sys
GUARD = [sys.executable, "-B", str(Path(__file__).resolve().parent / "lean_guard.py")]
from replay import ROOT, checked_input, require, sha

TERMS = ROOT/'kernel-terms.gz'
COMPILER = ROOT/'compiler.txt'
CODE = ROOT/'kernel-check.txt'
SCRIPT = ROOT/'kernel-export.txt'

def counts():
    with gzip.open(ROOT/'audit.json.gz') as f:
        d=json.load(f)
    return len(d['entries']),len(d['members'])

def scripts():
    src = checked_input()
    writer = src[:src.index('#print axioms')] + src[src.index('set_option maxRecDepth'):src.index('private def checkKernel')]
    writer += src[src.index('private def source?'):src.index('  let (direct, _) ← collectChecked')]
    writer += '''  let keys := input.keys.toArray.qsort Name.lt
  let constants := keys.map fun n => input[n]!
  let some path ← IO.getEnv "CONTACT_TERMS" | throwError "Missing destination"
  let data : ModuleData := { isModule := false, imports := #[], constNames := keys,
                             constants := constants, extraConstNames := #[], entries := #[] }
  saveModuleData path `ContactProofs data
  IO.println s!"Saved {constants.size} constants"
'''
    return writer, reader(src).replace('DATA_COUNT',str(counts()[0]))

def export(writer,checker):
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/'proofs'
        env=dict(os.environ,CONTACT_TERMS=str(path))
        cmd=['sh','lean.sh']
        compiler=subprocess.check_output(cmd+['--version'],text=True,cwd=ROOT)
        p=subprocess.run(cmd+['-s','131072','--stdin'],input=writer,text=True,
                         cwd=ROOT,env=env,capture_output=True)
        require(p.returncode==0 and p.stdout.strip()==f'Saved {counts()[0]} constants',
                p.stdout[:1700]+p.stderr[:1700])
        print(p.stdout.strip(),path.stat().st_size,'bytes',flush=True)
        with path.open('rb') as src, TERMS.open('wb') as raw:
            with gzip.GzipFile(filename='',fileobj=raw,mode='wb',compresslevel=6,mtime=0) as f:
                shutil.copyfileobj(src,f)
        COMPILER.write_text(compiler)
        SCRIPT.write_text(writer)
        CODE.write_text(checker)
        print('Compressed',TERMS.stat().st_size,'bytes',flush=True)

def reader(src):
    # Re-elaborate the standalone datum independently and compare its body.
    literal=(ROOT/'prior'/'ReturnSingleInput.lean').read_text()
    result="import Lean\n"+literal[literal.index('namespace '):]+'\n'
    local=(ROOT/'prior/ReturnBareInput.lean').read_text()
    result+=local[local.index('namespace '):]+'\n'
    one=(ROOT/'prior/ReturnOneInput.lean').read_text()
    result+=one[one.index('namespace '):]+'\n'
    row=(ROOT/'prior/ReturnRowInput.lean').read_text()
    result+=row[row.index('namespace '):]+'\n'
    obs=(ROOT/'prior/RowObservation.lean').read_text()
    result+=obs[obs.index('namespace '):]+'\n'
    raw=(ROOT/'prior/TransportInput.lean').read_text()
    result+=raw[raw.index('namespace '):]+'\n'
    pol=(ROOT/'prior/PolarInput.lean').read_text()
    result+=pol[pol.index('namespace '):]+'\n'
    unit=(ROOT/'prior/UnitInput.lean').read_text()
    result+=unit[unit.index('namespace '):]+'\n'
    prior=(ROOT/'prior/InterInput.lean').read_text()
    result+=prior[prior.index('namespace '):]+'\n'
    current=(ROOT/'prior/CoordInput.lean').read_text()
    result+=current[current.index('namespace '):]+'\n'
    result+=src[src.index('/-! Construct a new'):src.index('private def source?')]
    result+=src[src.index('private def forbidden ('):src.index('private def forbiddenDirect')]
    result+='''open Elab Command in
run_cmd do
  let (data, _) ← readModuleData "proofs"
  unless data.imports.isEmpty && data.entries.isEmpty && data.extraConstNames.isEmpty &&
      !data.isModule && data.constants.size == DATA_COUNT &&
      data.constNames == data.constants.map ConstantInfo.name do
    throwError "Unexpected content in proof data"
  let mut input : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    let n := c.name
    if input.contains n || forbidden n || c.isAxiom || c.isUnsafe || c.isPartial then
      throwError s!"Rejected declaration {n}"
    if let .quotInfo _ := c then throwError "Quotient primitive"
    input := input.insert n c
  let datumName := `Concise.ContactInput.datum
  let some fresh := (← getEnv).checked.get.find? datumName | throwError "No source statement"
  let some stored := input[datumName]? | throwError "No stored statement"
  unless fresh.type == stored.type && fresh.value? true == stored.value? true &&
      fresh.levelParams == stored.levelParams do throwError "The formal datum changed"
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
  let observeName := `Concise.ContactInput.observe
  let some obs := (← getEnv).checked.get.find? observeName | throwError "Missing literal observation"
  let some storedObs := input[observeName]? | throwError "Missing stored observation"
  unless obs.type == storedObs.type && obs.value? true == storedObs.value? true &&
      obs.levelParams == storedObs.levelParams do throwError "Changed observation"
  for n in [`Concise.ContactInput.shiftBy, `Concise.ContactInput.translateAll, `Concise.ContactInput.matched, `Concise.ContactInput.complexRow, `Concise.ContactInput.realRow, `Concise.ContactInput.coherent, `Concise.ContactInput.variation, `Concise.ContactInput.readings, `Concise.ContactInput.oppositeTotal, `Concise.ContactInput.singleReturn, `Concise.ContactInput.stableColumn, `Concise.ContactInput.unscaled, `Concise.ContactInput.transverse, `Concise.ContactInput.edgeReturn] do
    let some v := (← getEnv).checked.get.find? n | throwError s!"Missing input {n}"
    let some p := input[n]? | throwError s!"Missing stored input {n}"
    unless v.type == p.type && v.value? true == p.value? true &&
        v.levelParams == p.levelParams do throwError s!"Changed input {n}"
  IO.println "All nineteen standalone statements match the proof data"
'''
    result+=src[src.index('  let proofNames :='):src.index('  let mut entries := #[]')]
    result+='''  let mut entries := #[]
  for n in input.keys.toArray.qsort Name.lt do
    let c := input[n]!
    entries := entries.push (Json.arr #[toJson n.toString, toJson (kindOf c), named c.getUsedConstantsAsSet.toList])
'''
    result+=src[src.index('  let allProofs :='):src.index('  let report := Json.mkObj')]
    return result+'''  let report := Json.mkObj [("entries", Json.arr entries), ("members", named pairs),
    ("generated", named generated), ("trust", toJson checked.header.trustLevel.toNat)]
  IO.FS.writeFile "report.json" report.compress
'''

def check(lean,writer,checker):
    require(SCRIPT.read_text()==writer and CODE.read_text()==checker,'Changed independent checker')
    env={k:v for k,v in os.environ.items() if k not in
         ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_PLUGIN_PATH','LEAN_PACKAGE_NAME')}
    # Resolve toolchain shims before entering the empty working directory.
    prefix=subprocess.check_output(GUARD+[lean,'--print-prefix'],text=True,cwd=ROOT,env=env).strip()
    lean=str(Path(prefix)/'bin'/'lean')
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        compiler=subprocess.check_output(GUARD+[lean,'--version'],text=True,cwd=work,env=env)
        require(compiler==COMPILER.read_text(),'Use the exact Lean build in compiler.txt')
        with gzip.open(TERMS,'rb') as src, (work/'proofs').open('wb') as dst:
            shutil.copyfileobj(src,dst)
        p=subprocess.run(GUARD+[lean,'-DwarningAsError=true','-s','131072','--stdin'],
                         cwd=work,env=env,input=checker,text=True,capture_output=True)
        print(p.stdout[:2000],flush=True)
        require(p.returncode==0 and not p.stderr,p.stderr[:2000] or 'Lean replay failed')
        require(p.stdout.splitlines()==[
          "'Concise.ContactInput.datum' does not depend on any axioms",
          "'Concise.ContactInput.squares' does not depend on any axioms",
          "'Concise.ContactInput.phase' does not depend on any axioms",
          "'Concise.ContactInput.rows' does not depend on any axioms",
          "'Concise.ContactInput.observe' does not depend on any axioms",
          "'Concise.ContactInput.shiftBy' does not depend on any axioms",
          "'Concise.ContactInput.translateAll' does not depend on any axioms",
          "'Concise.ContactInput.matched' does not depend on any axioms",
          "'Concise.ContactInput.complexRow' does not depend on any axioms",
          "'Concise.ContactInput.realRow' does not depend on any axioms",
          "'Concise.ContactInput.coherent' does not depend on any axioms",
          "'Concise.ContactInput.variation' does not depend on any axioms",
          "'Concise.ContactInput.readings' does not depend on any axioms",
          "'Concise.ContactInput.oppositeTotal' does not depend on any axioms",
          "'Concise.ContactInput.singleReturn' does not depend on any axioms",
          "'Concise.ContactInput.stableColumn' does not depend on any axioms",
          "'Concise.ContactInput.unscaled' does not depend on any axioms",
          "'Concise.ContactInput.transverse' does not depend on any axioms",
          "'Concise.ContactInput.edgeReturn' does not depend on any axioms",
          'All nineteen standalone statements match the proof data',
          'Corrupted proof rejected',
          f'Verified {counts()[1]} arbitrary recording chains under au_solution',
          f'Verified {counts()[1]} arbitrary recording chains under rax_solution',
          f'Verified {counts()[1]} paired memberships under rf_solution for all n and m'],
          'Incomplete controls')
        graph=json.load(gzip.open(ROOT/'audit.json.gz'))
        ref={k:graph[k] for k in ('members','generated','trust')}
        ref['entries']=[[n,k,deps] for n,mod,k,typ,deps in graph['entries']]
        require(json.loads((work/'report.json').read_text())==ref,'Reconstructed graph mismatch')
        print(f'Replayed {counts()[0]:,} declarations and matched the saved dependency graph at trust level zero.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',default='lean',help='Lean executable, see compiler.txt')
    p.add_argument('--export',action='store_true',help='Regenerate proof data from the local project build first')
    args=p.parse_args()
    writer,checker=scripts()
    if args.export:
        export(writer,checker)
    else:
        for line in (ROOT/'SHA256SUMS').read_text().splitlines():
            digest,path=line.split('  ',1)
            require(sha(ROOT/path)==digest,'File changed '+path)
    check(args.lean,writer,checker)

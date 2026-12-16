"""A direct Lean build with Init alone, followed by a separate empty-kernel check."""
from pathlib import Path
import argparse, subprocess, json, re, hashlib, os
ROOT=Path(__file__).resolve().parent
def must(b,msg):
    if not b: raise ValueError(msg)
def sha(s): return hashlib.sha256(s.encode()).hexdigest()
def assemble():
    prior=ROOT/'prior'/'reduction-input.txt'
    audit=prior.read_text()
    must(sha(audit)=='c78dc8cd6b13f1224ed419fada64b473ef59ed9b31dde67b36d72a6af7c7db73','Previous kernel checker changed')
    proof=(ROOT/'ReturnFiniteRules.lean').read_text()
    roots=['Concise.FiniteRules.'+n for n in re.findall(r'^theorem (\w+)',proof,re.M)]
    must(len(roots)==24,'Theorems')
    a=audit[audit.index('/-! Construct a new'):audit.index('private def source?')]
    b=audit[audit.index('  let proofNames := input.toList'):audit.index('  let some (.thmInfo original)')]
    src=proof.replace('import Init','import Lean')+'\n'+a+"""
open Elab Command in
run_cmd do
  let env ← getEnv
  let roots : List Name := """+'['+', '.join(chr(96)+n for n in roots)+']'+"""
  let mut seen : CollectAxioms.State := {}
  for r in roots do
    let (_,s) := ((CollectAxioms.collect r).run env).run seen
    unless s.axioms.isEmpty do throwError "Unexpected axioms {r}"
    seen := s
  let mut input : Std.HashMap Name ConstantInfo := {}
  for n in seen.visited.toList do
    let some c := env.checked.get.find? n | throwError "Missing {n}"
    if c.isAxiom || c.isUnsafe || c.isPartial then throwError "Invalid {n}"
    if let .quotInfo _ := c then throwError "Quotient {n}"
    if let .opaqueInfo _ := c then throwError "Opaque {n}"
    if let some mi := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[mi.toNat]!
      unless (`Init).isPrefixOf m do throwError "Unexpected {n} from {m}"
    input := input.insert n c
"""+b+"""
  for r in roots do
    let some (.thmInfo original) := input[r]? | throwError "Missing control {r}"
    let bad := Declaration.thmDecl {original with name := `Bad ++ r, value := mkSort .zero}
    match checked.toKernelEnv.addDeclCore 0 bad none with
    | .ok _ => throwError "Corrupted proof accepted {r}"
    | .error _ => IO.println s!"Rejected corrupted proof {r}"
  IO.println s!"Replayed {input.size} declarations including {proofNames.length} theorems and generated {generated.length} recursors."
  IO.println ("NAMES " ++ (named input.keys).compress)
"""
    return src,roots

def run(src):
    lean=Path(os.environ.get('LEAN_SYSROOT','/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct'))
    env=os.environ.copy()
    env.pop('LEAN_SRC_PATH',None)
    env.pop('LEAN_PATH',None)
    env.update(LEAN_SYSROOT=str(lean),LEAN_NUM_THREADS='1')
    proc=subprocess.run([str(lean/'bin/lean'),'-s','131072','-DwarningAsError=true','--stdin'],input=src,text=True,cwd=ROOT,env=env,
        stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if proc.returncode:print(proc.stdout[-2300:])
    proc.check_returncode()
    return proc.stdout

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--save',action='store_true')
    args=ap.parse_args()
    src,roots=assemble()
    simple=run((ROOT/'ReturnFiniteRules.lean').read_text())
    results=run(src)
    must(results.startswith(simple),'Print statements differ')
    for r in roots:
        must(f"'{r}' does not depend on any axioms" in simple,'Root check '+r)
        must('Rejected corrupted proof '+r in results,'Control '+r)
    prefix,names=results.split('NAMES ')
    print(prefix.strip().splitlines()[-1])
    doc={'log':prefix,'names':json.loads(names),'roots':roots,'source':sha(src)}
    if args.save:
        (ROOT/'core-audit.json').write_text(json.dumps(doc,indent=2,ensure_ascii=False)+'\n')
    must(doc==json.loads((ROOT/'core-audit.json').read_bytes()),'Evidence drift')


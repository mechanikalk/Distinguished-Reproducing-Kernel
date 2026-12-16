"""Independently replay just the reduction before the full recovery theorem."""
from replay_orbit import ROOT, NS, check_paths, assemble, require, sha, names
from pathlib import Path
import argparse
import json
import shutil
import subprocess
import tempfile

def reduction(criterion=False):
    full,_=assemble()
    i=full.index('theorem pc_involution ')
    src='import ReturnFrameRegister\nimport Lean\n\n'+full[full.rindex('set_option autoImplicit',0,i):full.index('#print axioms oc_marked')]+ '#print axioms oc_marked\nend '+NS[:-1]+'\n'
    if criterion:
        insert=full.index('theorem sq_three ')
        src+=full[full.rindex('set_option autoImplicit',0,insert):full.index('theorem oc_equation ')]
        src+='#print axioms oc_exact\nend '+NS[:-1]+'\n'
    target='oc_exact' if criterion else 'oc_marked'
    audit=full[full.index('/-! Construct a new'):]
    src+=audit[:audit.index('  let names : Array Name := #[')]
    src=src.replace('Joint.oc_tower\n','Joint.'+target+'\n')
    src+='  let (input, _) ← collectChecked env ['+names([NS+target])+'] blocked true\n'
    src+=audit[audit.index('  let proofNames := input.toList'):audit.index('  let mut entries := #[')]
    src+=audit[audit.index('  let some (.thmInfo original)'):audit.index('  -- Rebuild the receipts')]
    src+='''
  unless !(checked.contains `Nat) && !(checked.contains `Bool) do
    throwError "Unexpected iteration type"
  IO.println s!"Reduction replayed {input.size} declarations including {proofNames.length} proofs and generated {generated.length} recursors."
  IO.println ("REDUCTION_NAMES " ++ (named input.keys).compress)
'''
    return src

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--save',action='store_true')
    ap.add_argument('--criterion',action='store_true',help='Replay the full equivalence including the product test')
    args=ap.parse_args()
    check_paths()
    src=reduction(args.criterion)
    with tempfile.TemporaryDirectory() as temp:
        for f in ['lean.sh','lean_path.txt','forbidden.txt']:
            shutil.copyfile(ROOT/f,Path(temp)/f)
        run=subprocess.run(['sh','lean.sh','-s','131072','--stdin'],cwd=temp,input=src,
            text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    out=run.stdout.splitlines()
    rows=[l.removeprefix('REDUCTION_NAMES ') for l in out if l.startswith('REDUCTION_NAMES ')]
    log=['Reduction input '+sha(src.encode())]+[l for l in out if not l.startswith('REDUCTION_NAMES ')]
    print('\n'.join(l for l in log if 'does not depend on any axioms' not in l)[:2500])
    require(run.returncode==0 and len(rows)==1 and 'Corrupted proof rejected' in log,'Independent reduction failed')
    files={'reduction-input.txt':src,'reduction-replay.log':'\n'.join(log)+'\n',
           'reduction-names.json':json.dumps(json.loads(rows[0]),ensure_ascii=False,indent=2)+'\n'}
    if args.criterion:
        files={k.replace("reduction-","criterion-"):v for k,v in files.items()}
    for f,v in files.items():
        if args.save:
            (ROOT/f).write_text(v)
        else:
            require((ROOT/f).read_text()==v,'Independent replay differs '+f)
if __name__=='__main__':
    main()

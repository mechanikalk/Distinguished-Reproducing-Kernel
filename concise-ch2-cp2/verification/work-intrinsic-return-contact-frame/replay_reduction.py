"""Independently replay just the reduction before the full recovery theorem."""
from replay_frame import ROOT, NS, assemble, require, sha, names
from pathlib import Path
import argparse
import json
import shutil
import subprocess
import tempfile

def reduction():
    full,_=assemble()
    i=full.index('theorem cf_transfer ')
    src='import ReturnUnitRecord\nimport Lean\n\n'+full[full.rindex('set_option autoImplicit',0,i):full.index('#print axioms cf_exact')]+ '#print axioms cf_exact\nend '+NS[:-1]+'\n'
    audit=full[full.index('/-! Construct a new'):]
    src+=audit[:audit.index('  let names : Array Name := #[')]
    src=src.replace('Joint.cf_tower\n','Joint.cf_exact\n')
    src+='  let (input, _) ← collectChecked env ['+names([NS+'cf_marked',NS+'cf_exact'])+'] blocked true\n'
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
    args=ap.parse_args()
    src=reduction()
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
    for f,v in files.items():
        if args.save:
            (ROOT/f).write_text(v)
        else:
            require((ROOT/f).read_text()==v,'Independent replay differs '+f)
if __name__=='__main__':
    main()

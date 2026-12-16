"""Inspect the proof dependencies of the operator results without the model."""
from replay_chart import assemble, NS, ROOT, sha, require
import argparse
import json
import subprocess

TESTS = 'dc_signs dc_sign_from_pair dc_actions dc_directions dc_half_pair dc_operator_iff dc_excludes_real dc_orientations'.split()

def source():
    proof, _ = assemble()
    names = ', '.join('`'+NS+n for n in TESTS)
    return proof.split('  let names : Array Name := #[',1)[0]+"""
  let (selected, _) ← collectChecked env ["""+names+"""] blocked true
  IO.println ("SELECTED " ++ (named selected.keys).compress)
"""

def check(write=False, fresh=False):
    path = ROOT/'operator-dependencies.json'
    code = source()
    if fresh:
        run = subprocess.run(['sh','lean.sh','-s','131072','--stdin'],cwd=ROOT,
            text=True,input=code,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if run.returncode:
            raise RuntimeError(run.stdout[-2000:])
        lines=[l[len('SELECTED '):] for l in run.stdout.splitlines() if l.startswith('SELECTED ')]
        require(len(lines)==1,'operator dependencies')
        obj = dict(input_sha256=sha(code.encode()),roots=TESTS,entries=sorted(json.loads(lines[0])))
        if write:
            path.write_text(json.dumps(obj,ensure_ascii=False,indent=1)+'\n')
        require(obj==json.loads(path.read_bytes()),'fresh operator dependency check')
    doc=json.loads(path.read_bytes())
    require(doc['roots']==TESTS and doc['input_sha256']==sha(code.encode()),'operator input')
    entries=set(doc['entries'])
    all_data=json.loads((ROOT/'chart-audit.json').read_bytes())
    require(len(entries)==len(doc['entries']) and {NS+n for n in TESTS} <= entries <= set(all_data['direct']),
        'operator scope')
    excluded = {'dc_map','dc_root','dc_chart','dc_weight','dc_response','script_sign_history'}
    unexpected = sorted(n for n in entries if '.Temperature.' in n or n.split('.')[-1] in excluded)
    require(not unexpected,'unexpected dependencies '+str(unexpected))
    print(f'Checked {len(entries)} dependencies of {len(TESTS)} operator results.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--save',action='store_true')
    check(p.parse_args().save,True)

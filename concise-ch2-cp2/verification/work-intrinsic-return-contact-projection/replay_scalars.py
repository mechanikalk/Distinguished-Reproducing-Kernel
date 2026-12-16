"""Replay the early scalar result and check both sides of the product boundary."""
from replay_reduction import reduction
from replay_reading import ROOT, NS, check_paths, require, sha, names
from pathlib import Path
import argparse
import json
import shutil
import subprocess
import tempfile
import re

def scalar_input():
    template=reduction(True)
    i=template.index('/-! Construct a new')
    module=(ROOT/'scalars/ContactArithmetic.lean').read_text()
    require(module.startswith('import ReturnContactDatum\n') and module.count('import ')==1,'Scalar imports')
    require(re.findall('^theorem (\\w+)',module,re.M)==['cpx_setup','cpx_arithmetic'],'Scalar inventory')
    src=template[:i]+module.split('\n',1)[1]
    audit=template[i:].replace('Joint.cpx_exact\n','Joint.cpx_arithmetic\n').replace('Joint.cpx_exact] blocked true','Joint.cpx_arithmetic] blocked true')
    mark='    none\n  return env.header.moduleNames[i]!'
    own='    if ['+names(NS+n for n in ['cpx_setup','cpx_arithmetic'])+'].any (fun p => p.isPrefixOf n) then some `ContactArithmetic else\n'
    audit=audit.replace(mark,own+mark)
    k=audit.index('  let proofNames := input.toList')
    audit=audit[:k]+'  let (pre, _) ← collectChecked env ['+names([NS+'cpx_setup'])+'] blocked true\n'+audit[k:]
    audit=audit.replace('  IO.println ("REDUCTION_NAMES ', '  IO.println ("SETUP_NAMES " ++ (named pre.keys).compress)\n  IO.println ("REDUCTION_NAMES ')
    return src+audit

def check_sets(full,pre):
    require(set(pre)<set(full) and len(set(full))==len(full) and len(set(pre))==len(pre),'Scalar closure counts')
    def check(names,banned,needed):
        terms={n.split('.')[-1] for n in names}
        require(not banned & terms,'Scalar dependency '+repr(banned & terms))
        require(not needed-terms,'Missing scalar supplier '+repr(needed-terms))
    no={'Nat','Bool','Dual','Cube','rf_solution','IntrinsicChart','WholeComparison','Start',
        'cpx_tower','rdr_tower','PointLogic','Temperature','Response','fold_record'}
    check(full,no,{'cpx_datum','cpx_exact','cpx_setup','cpx_arithmetic','uc_scalar','sy_skew','AxialPhase'})
    check(pre,no|{'cpx_exact','cpx_datum','phl_cycle','phl_read','rdr_datum','uc_process','uc_scalar'},
        {'cpx_setup','cpx_base','cpx_marked','uc_roots','phl_nonreal','ring','arithmetic',
        'two_sided_inverse','norm_sum_live','Times','Plus','Adjoint','rg_recur'})

def check_saved():
    src=scalar_input()
    path=ROOT/'scalars'
    require(src==(path/'scalar-input.txt').read_text(),'Stale scalar input')
    log=(path/'scalar-replay.log').read_text().splitlines()
    require(log[0]=='Scalar input '+sha(src.encode()) and 'Corrupted proof rejected' in log,'Scalar checks')
    for n in ['cpx_setup','cpx_arithmetic']:
        require("'"+NS+n+"' does not depend on any axioms" in log,'Missing scalar receipt')
    full,pre=(json.loads((path/(s+'-names.json')).read_text()) for s in ['scalar','setup'])
    check_sets(full,pre)
    require(log[-1].startswith('Reduction replayed '+str(len(full))+' declarations including '),'Scalar count')
    return full,pre

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--save',action='store_true')
    args=ap.parse_args()
    check_paths()
    src=scalar_input()
    with tempfile.TemporaryDirectory() as temp:
        for f in ['lean.sh','lean_path.txt','forbidden.txt']:
            shutil.copyfile(ROOT/f,Path(temp)/f)
        run=subprocess.run(['sh','lean.sh','-s','131072','--stdin'],cwd=temp,input=src,
            text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    out=run.stdout.splitlines()
    rows=[l.removeprefix('REDUCTION_NAMES ') for l in out if l.startswith('REDUCTION_NAMES ')]
    pre=[l.removeprefix('SETUP_NAMES ') for l in out if l.startswith('SETUP_NAMES ')]
    log=['Scalar input '+sha(src.encode())]+[l for l in out if not l.startswith(('REDUCTION_NAMES ','SETUP_NAMES '))]
    print('\n'.join(l for l in log if 'does not depend on any axioms' not in l)[:2500])
    require(run.returncode==0 and len(rows)==len(pre)==1 and 'Corrupted proof rejected' in log,'Independent reduction failed')
    check_sets(json.loads(rows[0]),json.loads(pre[0]))
    files={'scalars/scalar-input.txt':src,'scalars/scalar-replay.log':'\n'.join(log)+'\n',
           'scalars/setup-names.json':json.dumps(json.loads(pre[0]),ensure_ascii=False,indent=2)+'\n',
           'scalars/scalar-names.json':json.dumps(json.loads(rows[0]),ensure_ascii=False,indent=2)+'\n'}
    for f,v in files.items():
        if args.save:
            (ROOT/f).write_text(v)
        else:
            require((ROOT/f).read_text()==v,'Independent replay differs '+f)
    check_saved()
if __name__=='__main__':
    main()

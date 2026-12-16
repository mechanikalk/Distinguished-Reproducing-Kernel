"""Fresh checks for the two swap proofs. No files written without --save."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
SUPPORT = '070497c65e1027934a6e520d6e51341adc6c28dbf805e0e2d8eee80614975b22'
NS = 'Concise.Swap.'
CAL = 'Concise.Front.'
THREE = [
    'Concise.NativeFiniteSumSemantics.allParameters_self',
    'Concise.NativeFrameKernelMeaning.allParameters_self',
    'Concise.NativeKernelReturnProblemMeaning.allParameters_self']
TAIL = 'Concise.TrianglePhase.affineTail_lift'
OLD = THREE + ['Concise.ProjectiveArithmetic.numberPoint_ne_zero',
               'Concise.ProjectiveInterpretation.ofComplex._proof_1',
               'Concise.AffineStabilizerMoment.affineLift_nonzero',
               'Concise.SignedMetricReadout.affineLift_nonzero',TAIL]
MIRRORS = [
    (NS+'unionPremise','Multiset.ndunion._proof_1'),
    (NS+'erasePremise','Multiset.erase._proof_1'),
    (NS+'consPremise','Multiset.cons._proof_1'),
    (CAL+'forgetInverse','EquivLike.toFunLike._proof_1')]
MIRRORS += list(zip([CAL+n+'Conclusion' for n in
    'parameter frame return point chart moment metric tail'.split()], OLD))
MIRRORS += list(zip([NS+n for n in 'assignment frame returned tail'.split()], THREE+[TAIL]))

def sha(b):
    return hashlib.sha256(b).hexdigest()

def require(test, msg):
    if not test:
        raise ValueError(msg)

def read(fn):
    return (ROOT/fn).read_text()

def names(s):
    return {NS+n:('definition' if k=='def' else k) for k,n in re.findall(r'^(def|theorem) (\w+)',s,re.M)}

def reportLines(roots):
    return ''.join('#print axioms '+n+'\n' for n in roots)

def assemble(history=False):
    main = read('Swap.lean')
    roots = names(main)
    src = 'import Lean\n'
    fixes = 'let fixes : List (Name × Name) := []'
    mirrors = []
    if history:
        support=gzip.decompress((ROOT/'front.txt.gz').read_bytes())
        require(sha(support)==SUPPORT,'historical support input')
        lines=support.decode().splitlines()
        src='import Concise\nimport Lean\n'+'\n'.join(lines[32:4516])+'\n'
        fixes=lines[5695].strip().replace('(`List.mem_append, `Concise.Front.splitAppend), ','')
        require(fixes.startswith('let fixes : List (Name × Name) := #['),'repair table')
        mirrors=MIRRORS
        aux=read('Historical.lean')
        main += '\n'+aux
        roots.update(names(aux))
    audit=read('Audit.lean')
    audit=audit.replace('SWAP_ROOTS',', '.join('`'+n for n in roots))
    audit=audit.replace('SWAP_COMPARISONS',', '.join('(`'+n+', `'+m+')' for n,m in mirrors))
    audit=audit.replace('SWAP_FIXES',fixes)
    source=src+main+'\n'+('' if history else reportLines(roots))+'\n'+audit
    return source,roots

def command(src, history):
    env=os.environ.copy()
    env.pop('LEAN_SRC_PATH',None)
    cmd=['sh','../lean.sh']
    if history:
        base=ROOT.parents[2]
        lean=Path(os.environ.get('SWAP_TOOLCHAIN','/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct'))
        libs=[base/'.lake/build/lib/lean']
        libs+=[d/'.lake/build/lib/lean' for d in sorted((base/'.lake/packages').iterdir())
               if (d/'.lake/build/lib/lean').is_dir()]
        env.update(LEAN_SYSROOT=str(lean),LEAN_NUM_THREADS='1',LEAN_PATH=':'.join(str(p) for p in libs))
        cmd=[str(lean/'bin/lean'),'-DwarningAsError=true']
    version=subprocess.check_output(cmd+['--version'],text=True,env=env,cwd=ROOT).strip()
    check=subprocess.run(cmd+['-s','131072','--stdin'],text=True,env=env,cwd=ROOT,input=src,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if check.returncode:
        print('\n'.join(s for s in check.stdout.splitlines() if not s.startswith('SWAP_REPORT '))[:4000])
    check.check_returncode()
    return version,check.stdout

def run(history=False,save=False):
    src,roots=assemble(history)
    if not history:
        # The core file also checks without importing any auditing utilities.
        _,direct=command(read('Swap.lean')+'\n'+reportLines(roots),False)
    version,stdout=command(src,history)
    evidence=[s[12:] for s in stdout.splitlines() if s.startswith('SWAP_REPORT ')]
    require(len(evidence)==1,'missing evidence')
    data=json.loads(evidence[0])
    data.update(lean=version,input_sha256=sha(src.encode()),historical=history,newly_proved=[])
    report=''.join(s+'\n' for s in stdout.splitlines() if not s.startswith('SWAP_REPORT '))
    if not history:
        require(report==direct,'different standalone result')
    else:
        require(report=='','unexpected historical output')
    prefix='history' if history else 'swap'
    report+=f"{len(data['rows'])} declarations, {data['checked']} checked in a fresh kernel, {len(data['comparisons'])} historical comparisons.\n"
    files={prefix+'-audit.json':json.dumps(data,indent=1,sort_keys=True,ensure_ascii=False)+'\n',
           prefix+'-replay.log':report}
    for name,body in files.items():
        if save:
            (ROOT/name).write_text(body)
        require(read(name)==body,'replay mismatch '+name)
    print(prefix,report.splitlines()[-1])

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save',action='store_true')
    opt=parser.add_mutually_exclusive_group()
    opt.add_argument('--core',action='store_true')
    opt.add_argument('--history',action='store_true')
    params=parser.parse_args()
    if not params.history:
        run(False,params.save)
    if not params.core:
        run(True,params.save)

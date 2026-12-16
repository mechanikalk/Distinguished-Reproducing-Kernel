"""Generate an empty-kernel replay from the predecessor's reviewed checker."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import argparse, gzip, hashlib, json, re, shutil, subprocess, tempfile

ROOT = Path(__file__).resolve().parent
NS = 'Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.'
BASE = ROOT/'prior'
INHERITED = set()

def require(test,msg):
    if not test:
        raise ValueError(msg)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def modules():
    return {p.stem:p for p in sorted(ROOT.glob('*.lean'))}

def declarations():
    found = {}
    for module,p in modules().items():
        src = p.read_text()
        prefix = '.'.join(re.findall(r'^namespace ([\w.]+)',src,re.M))+'.'
        for kind,name in re.findall(r'^(def|abbrev|class|structure|instance|inductive|theorem) (\w+)',src,re.M):
            require(prefix+name not in found, name)
            found[prefix+name] = [module,kind]
    return found

def scopes():
    all_names = declarations()
    def group(*names):
        return [n for n,(m,k) in all_names.items() if m.startswith(names)]
    def joint(*names):
        return [NS+n for n in names]
    return {
        'literal':['Concise.ContactInput.datum'],
        'basis':joint('sgl_datum'),
        'motion':joint('still_base','still_weak_read'),
        'metric':joint('sgl_metric','sgl_unit','sgl_direction'),
        'radial':joint('sgl_required','sgl_distinct','sgl_pin'),
        'turn':joint('sgl_rotate','rcl_exact'),
        'frame':joint('sgl_exact','sgl_derived'),
        'equivalence':joint('sgl_previous'),
        'central':joint('zcn_two','zcn_return'),
        'cell':joint('sgl_one','sgl_one_iff','sgl_every'),
        'arithmetic':joint('sgl_arithmetic'),
        'solution':joint('sgl_fixed','sgl_equation'),
        'recovery':joint('sgl_full'),
        'recording':joint('sgl_membership'),
        'inhabited':joint('sgl_exists'),
        'geometry':['Concise.TransverseLab.Three.single_obstruction'],
        'dimension':['Concise.TransverseLab.Three.single_complex','Concise.TransverseLab.Three.growth_complex','Concise.TransverseLab.Three.collision'],
        'independence':joint('sgl_failure'),
        'newproofs':list(all_names),
    }

def checked_input():
    for name,expected in {
        'projection-input.txt':'7a75b23ba716e4457d2253ed58e52fe18fa39b83ced10e920bfce8c6508ad2f9',
        'replay-input.txt':'35b82aa6ddb469bc3b2ea548a183795b4f2465cf0cffbf8e4bbad1396590e43f',
        'audit.json.gz':'d34db039708c8c335681242d4fa75c9ae7860d8fe77579862577ca0981c97fe5',
    }.items():
        require(sha(BASE/name)==expected,'Predecessor changed '+name)
    t=(BASE/'replay-input.txt').read_text()
    roots=declarations()
    def lean_list(ns):
        return '['+', '.join(chr(96)+n for n in ns)+']'
    src=''.join('import '+m+'\n' for m in modules()) + t[:t.index('#print axioms ')]
    src+=''.join('#print axioms '+n+'\n' for n in roots)
    header=t[t.index('/-! Construct a new'):t.index('  let (input, _) ← collectChecked env')]
    prefix='private def directRoot := '+chr(96)+NS
    require(header.count(prefix+'ent_full')==1,'Expected negative control')
    src+=header.replace(prefix+'ent_full',prefix+'sgl_full')
    inherited=t[t.index('  let (input, _) ← collectChecked env'):].splitlines()[0].split(' env (')[1].split(') blocked')[0]
    src+='  let (input, _) ← collectChecked env ('+inherited+' ++ '+lean_list(roots)+') blocked false\n'
    demos={'ReturnContactLabField','ReturnContactLabCounter','ReturnContactLabGrowth','ReturnSingleCounter','ReturnSingleFailure'}
    abstract=[n for n,(m,_) in roots.items() if n!=NS+'sgl_exists' and m not in demos]
    src+='  let (direct, _) ← collectChecked env '+lean_list(abstract)+' blocked true\n'
    src+=t[t.index('  let proofNames := input.toList'):t.index('  let literal ← collectScope')]
    for key,ns in scopes().items():
        require(set(ns)<=roots.keys(),'Bad scope '+key)
        src+='  let '+key+' ← collectScope input '+lean_list(ns)+'\n'
    src+=t[t.index('  let allProofs := proofNames.length'):t.index('  let report := Json.mkObj')]
    src+='\n  let report := Json.mkObj [("entries",Json.arr entries),("members",named pairs),\n'
    src+='    ("generated",named generated),("trust",toJson checked.header.trustLevel.toNat),("direct",named direct.keys),\n'
    src+=',\n'.join('    ("'+key+'",named '+key+'.keys)' for key in scopes())
    return src+']\n  IO.println ("CONTACTS " ++ report.compress)\n'

def build(work):
    for p in ('lean.sh','lean_path.txt','forbidden.txt'):
        shutil.copyfile(ROOT/p,work/p)
    todo=modules()
    def compile_source(m,p):
        print('Building',m,flush=True)
        shutil.copyfile(p,work/p.name)
        r=subprocess.run(['sh','lean.sh','-s','131072','-o',m+'.olean',p.name],
            cwd=work,text=True,capture_output=True)
        require(r.returncode==0 and 'depends on axioms:' not in r.stdout, r.stdout+r.stderr)
    with ThreadPoolExecutor(max_workers=3) as workers:
        active={}
        while todo or active:
            unmet=set(todo)|set(active.values())
            for m,p in list(todo.items()):
                if not set(re.findall(r'^import (\w+)',p.read_text(),re.M)).intersection(unmet):
                    active[workers.submit(compile_source,m,p)]=m
                    del todo[m]
            require(active,'Import cycle')
            for future in wait(active,return_when=FIRST_COMPLETED).done:
                active.pop(future)
                future.result()

def run(work,save):
    src=checked_input()
    print('Replaying',len(declarations()),'local names and the prior tower',flush=True)
    p=subprocess.run(['sh','lean.sh','-s','131072','--stdin'],input=src,cwd=work,text=True,capture_output=True)
    lines=p.stdout.splitlines()
    if p.returncode!=0 or not lines or not lines[-1].startswith('CONTACTS '):
        print(p.stderr[:3500])
        print('\n'.join(x[:410] for x in lines if 'does not depend on' not in x)[:4800])
        raise ValueError('Lean replay failed')
    data=json.loads(lines.pop().split(' ',1)[1])
    log='\n'.join(lines)+'\n'
    print(log.splitlines()[-2:],len(data['entries']),len(data['generated']),flush=True)
    if save:
        (ROOT/'replay-input.txt').write_text(src)
        (ROOT/'replay.log').write_text(log)
        (ROOT/'audit.json.gz').write_bytes(gzip.compress(json.dumps(data,sort_keys=True,ensure_ascii=False,separators=(',',':')).encode(),mtime=0))
    else:
        require(src==(ROOT/'replay-input.txt').read_text(),'Changed input')
        require(log==(ROOT/'replay.log').read_text(),'Changed log')
        require(data==json.load(gzip.open(ROOT/'audit.json.gz')),'Changed graph')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save',action='store_true')
    parser.add_argument('--built',action='store_true',help='Use existing local objects instead of rebuilding')
    args=parser.parse_args()
    if args.built:
        run(ROOT,args.save)
    else:
        with tempfile.TemporaryDirectory() as temp:
            build(Path(temp))
            run(Path(temp),args.save)

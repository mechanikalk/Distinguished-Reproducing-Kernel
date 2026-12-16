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
    core = [n for n,(m,_) in all_names.items() if m not in ('ReturnOrderModels','ReturnOrderNumerals')]
    def joint(*names):
        return [NS+n for n in names]
    return {
        'literal':['Concise.ContactInput.rows'],
        'arithmetic':joint('ah_arithmetic'),
        'order':joint('ro_from_rows'),
        'fixed':joint('ro_subfield','ro_no_full','ro_root','ro_force'),
        'parts':joint('ri_from_rows'),
        'count':joint('rc_from_rows','roc_live','roc_discrete'),
        'powers':joint('rpow_from_rows','rpow_readings'),
        'measure':joint('rm_range','rm_cauchy','rm_endpoints'),
        'ball':joint('rball_from_rows','rball_regular'),
        'logic':joint('rbit_from_rows','rbit_limit'),
        'unit':joint('rmark_axis','rmark_shared'),
        'calibration':joint('rret_from_rows','rgc_from_rows','rgc_linear'),
        'return':joint('rord_return'),
        'comparison':joint('rnum_from_rows'),
        'inhabited':joint('rord_exists'),
        'pure':core,
        'alllocal':list(all_names),
    }

def checked_input():
    for name,expected in {
        'replay-input.txt':'765b843363e47b56320fd9509a1a6e8cd20c0c9658f62092e168688361fa4d06',
        'audit.json.gz':'6bc4566c4becaf7a6608285ad795258170bc5830661fa54b5db5169bde5ff92e',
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
    require(header.count(prefix+'au_return')==1,'Expected negative control')
    src+=header.replace(prefix+'au_return',prefix+'rord_return')
    inherited=t[t.index('  let (input, _) ← collectChecked env'):].splitlines()[0].split(' env (')[1].split(') blocked')[0]
    src+='  let (input, _) ← collectChecked env ('+inherited+' ++ '+lean_list(roots)+') blocked false\n'
    abstract=scopes()['pure']
    src+='  let (direct, _) ← collectChecked env '+lean_list(abstract)+' blocked true\n'
    src+=t[t.index('  let proofNames := input.toList'):t.index('  let sg_literal ← collectScope')]
    for key,ns in scopes().items():
        require(all(n in roots or ('`'+n) in t for n in ns),'Bad scope '+key)
        src+='  let sg_'+key+' ← collectScope input '+lean_list(ns)+'\n'
    src+=t[t.index('  let allProofs := proofNames.length'):t.index('  -- Each checked theorem')]
    chains=t[t.index('  -- Each checked theorem'):t.index('  -- Check both original tables')]
    require(chains.count('au_register')==1 and chains.count('au_solution')==2,'Recording rule')
    src+=chains
    src+=t[t.index('  -- Check both original tables'):t.index('  let report := Json.mkObj')]
    src+='\n  let report := Json.mkObj [("entries",Json.arr entries),("members",named pairs),\n'
    src+='    ("generated",named generated),("trust",toJson checked.header.trustLevel.toNat),("direct",named direct.keys),\n'
    src+=',\n'.join('    ("'+key+'",named sg_'+key+'.keys)' for key in scopes())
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

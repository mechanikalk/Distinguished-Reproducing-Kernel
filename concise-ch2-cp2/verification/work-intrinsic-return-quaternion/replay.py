"""Generate an empty-kernel replay from the predecessor's reviewed checker."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import argparse, gzip, hashlib, json, re, shutil, subprocess, tempfile

ROOT = Path(__file__).resolve().parent
NS = 'Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.'
BASE = ROOT/'prior'
INHERITED = {'ThirdLabCounter','ThirdLabTable','ThirdLabSymmetry','ContactArithmetic'}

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
        'basis':joint('pmx_datum'),
        'beforeCycle':joint('pmx_before'),
        'arithmetic':joint('pmx_arithmetic'),
        'reflection':joint('pmx_reflect','pmx_read'),
        'equivalence':joint('pmx_contact_iff'),
        'measurements':group('HistoricalGram'),
        'recovery':joint('pmx_tower'),
        'inhabited':joint('pmx_inhabited'),
        'geometry':group('ReturnTransverseLab')+joint('hqm_selection'),
        'growth':group('HamiltonClock','HamiltonFresh'),
        'tables':joint('hqm_tables'),
        'division':['Concise.Hamilton.carrier'],
        'trial':joint('hqm_trial'),
        'independence':joint('hqm_independence','hqm_expansion','hqm_internal'),
        'newproofs':[n for n,(m,k) in all_names.items() if m not in INHERITED],
    }

def checked_input():
    for name,expected in {
        'projection-input.txt':'7a75b23ba716e4457d2253ed58e52fe18fa39b83ced10e920bfce8c6508ad2f9',
        'projection-audit.json.gz':'e48094c09e8d0e54c8b6a3dad895cf6868b55474ecc22573eb3152788ee24596',
        'paired-extra.json':'22a1eddfafa958d4b30e0b2197f26f93d9c4a5b7c60f7e20fec851fecf9846f9',
    }.items():
        require(sha(BASE/name)==expected,'Predecessor changed '+name)
    t=(BASE/'projection-input.txt').read_text()
    roots=declarations()
    def lean_list(ns):
        return '['+', '.join(chr(96)+n for n in ns)+']'
    src=''.join('import '+m+'\n' for m in modules())
    origin=json.load(gzip.open(BASE/'projection-audit.json.gz'))
    src+=''.join('import '+m+'\n' for m in sorted({r['module'] for r in origin['rows']}))
    src+='import ReturnEdgeExamples\nimport ReturnEdgeRecord\nimport Lean\n\n'
    src+=''.join('#print axioms '+n+'\n' for n in roots)
    header=t[t.index('/-! Construct a new'):t.index('  let names : Array Name := #[')]
    a=header.index('  let some i := env.getModuleIdxFor?')
    b=header.index('  return env.header.moduleNames[i]!',a)
    header=header[:a]+'  let i ← env.getModuleIdxFor? n\n'+header[b:]
    header=header.replace(NS+'cpx_tower',NS+'hqm_internal')
    src+=header
    previous=t[t.index('  let names : Array Name := #['):].splitlines()[0].split(':= #')[1]
    extras=t[t.index('  let (input, owners) ← collectChecked env (types.keys ++ '):].splitlines()[0].split(' ++ ')[1].split(') blocked')[0]
    src+='  let inherited : List Name := '+previous+' ++ '+extras+'\n'
    src+='  let localRoots : List Name := '+lean_list(roots)+'\n'
    src+='  let (input, _) ← collectChecked env (inherited ++ localRoots) blocked false\n'
    abstract=[n for n,(m,_) in roots.items() if n!=NS+'pmx_inhabited' and
              (m.startswith(('Return','Historical','Contact','HamiltonClock','HamiltonFresh','HamiltonTables')) or n==NS+'hqm_selection')]
    src+='  let (direct, _) ← collectChecked env '+lean_list(abstract)+' blocked true\n'
    src+=t[t.index('  let proofNames := input.toList'):t.index('  let basis ← collectScope')]
    for key,ns in scopes().items():
        src+='  let '+key+' ← collectScope input '+lean_list(ns)+'\n'
    src+='  let allProofs := proofNames.length\n'
    src+=t[t.index('  let some (.thmInfo original)'):t.index('  -- Rebuild the receipts')]
    src+=t[t.index('  -- Check both original tables together'):t.index('  IO.println ("PAIR_NAMES "')]
    src+='\n  let report := Json.mkObj [("entries",Json.arr entries),("members",named pairs),\n'
    src+='    ("generated",named generated),("trust",toJson checked.header.trustLevel.toNat),("direct",named direct.keys),\n'
    src+=',\n'.join('    ("'+key+'",named '+key+'.keys)' for key in scopes())
    return src+']\n  IO.println ("QUATERNION " ++ report.compress)\n'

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
    if p.returncode!=0 or not lines or not lines[-1].startswith('QUATERNION '):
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

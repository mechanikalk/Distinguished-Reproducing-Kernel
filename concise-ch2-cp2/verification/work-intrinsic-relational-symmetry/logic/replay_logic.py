"""Compare all historical equality signatures and replay their structural reductions."""
import argparse, json, re, io, zipfile, os, subprocess, hashlib
from pathlib import Path
from collections import Counter
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
VERIFICATION=ROOT.parent
BASE=VERIFICATION.parent
UP=VERIFICATION/'work-intrinsic-script-limits'
LEAN=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
PIN='1a810a2eb226e8c1425072a6e8b1f67675b345518110b102cf71cf6fc07ab0bd'
GROWTH='5fa1c19a584ae02d6d2ec02314d6dc8d1965d9c5ac36766aec9fa622108ad87b'
PAIR='41882d44274fba619c3ca3753d7ee88e9573ba3c204c9c594d6ff3efc1cdcab6'
LOCAL='5c1cbe3b61832c5c291318587832b7eb61ccadf34a9638a6096b4351aafbb44d'
MOTION='83e88c6764fad687130ceaec9ab4936bb33ac20f6234b7acd53fe7d4a84b9714'
PAIRED='2d3661bd9a689651d0e9026d1630a5b4c9b879f705cb280d2e6b4d082b1f8e41'

def sha(data): return hashlib.sha256(data).hexdigest()
def require(ok,message):
    if not ok: raise ValueError(message)
def dump(data): return json.dumps(data,ensure_ascii=False,indent=1)+'\n'

def baseline():
    archive=(ROOT/'ObservedReturn.zip').read_bytes()
    require(sha(archive)==PIN,'observation archive')
    with zipfile.ZipFile(io.BytesIO(archive)) as ob:
        obs=json.loads(ob.read('work-intrinsic-observed-return/observed-history.json'))['classes']
        z=ob.read('work-intrinsic-observed-return/StateExtension.zip')
    with zipfile.ZipFile(io.BytesIO(z)) as state:
        arch=state.read('work-intrinsic-state-extension/GrowthClosure.zip')
        previous=json.loads(state.read('work-intrinsic-state-extension/helpers/helpers-audit.json'))
        templateA=state.read('work-intrinsic-state-extension/helpers/helpers-input.txt').decode()
        require(sha(templateA.encode())==previous['input_sha256'],'archived helper source')
    require(sha(arch)==GROWTH==previous['prior'],'growth closure archive')
    with zipfile.ZipFile(io.BytesIO(arch)) as z:
        src=z.read('work-intrinsic-growth-closure/PairExpansion.zip')
        groups=json.loads(z.read('work-intrinsic-growth-closure/closure-history.json'))['classes']
    require(sha(src)==PAIR,'pair expansion archive')
    with zipfile.ZipFile(io.BytesIO(src)) as z:
        def read(path): return z.read('work-intrinsic-pair-expansion/'+path)
        current=read('LocalReturn.zip')
        types=json.loads(read('types/types-audit.json'))
        repair=read('types/Repair.lean').decode()
        template=read('types/types-input.txt').decode()
        require(sha(template.encode())==types['input_sha256'] and
                sha(repair.encode())==types['sources']['Repair.lean'],'archived type evidence')
    require(sha(current)==LOCAL,'local return archive')
    with zipfile.ZipFile(io.BytesIO(current)) as z:
        m=z.read('work-intrinsic-local-return/MotionFrame.zip')
    require(sha(m)==MOTION,'motion frame archive')
    with zipfile.ZipFile(io.BytesIO(m)) as z:
        paired=z.read('work-intrinsic-motion-frame/PairedRecovery.zip')
        compat=z.read('work-intrinsic-motion-frame/replace/Native.lean').decode().split('namespace Concise.CompatibleCertificate')[1]
        compat='namespace Concise.CompatibleCertificate'+re.sub(r'^#print .*\n','',compat,flags=re.M)
    require(sha(paired)==PAIRED,'paired recovery archive')
    with zipfile.ZipFile(io.BytesIO(paired)) as z:
        def read(path): return z.read('work-intrinsic-paired-recovery/'+path)
        pins=json.loads(read('legacy/legacy-pins.json'))
        require(sha(read('energy/energy-input.txt'))==pins.pop('../energy/energy-input.txt'),'prior input')
        graph=read('remaining-template.txt').decode()
        old=json.loads(read('remaining-axioms.json'))['rows']
        rows=json.loads(read('candidates.json'))['residual']
        excluded=read('forbidden.txt').decode().split()
    names=sorted(n for n,r in old.items() if r['type'])
    require(len(old)==2718 and len(names)==2416,'prior count')
    require(all(sorted(old[n]['full'])==rows[n]['axioms'] for n in names),'historical rows')
    targets=sorted(n for n,t in groups.items() if t in ('open_repaired','open_filtered'))
    require(len(targets)==162 and all(('._simp_' in n or n.endswith('.injEq')) for n in targets),'helper population')
    forms={}
    for n in targets:
        signature=' '.join(rows[n]['statement'].replace(n,'').replace('@','').strip().split())
        forms.setdefault(signature,[]).append(n)
    require(len(forms)==36,'forms')
    require(targets==sorted(n for n,c in obs.items() if c in ('open_filtered','open_repaired')),'old scope')
    return dict(previous=previous, priorInput=templateA,groups=groups,targets=targets,forms=list(forms.values()),compat=compat,graph=graph,template=template,repair=repair,types=types,pins=pins,names=names,old=old,rows=rows,excluded=excluded)

def run(src,prior):
    for path,digest in prior['pins'].items():
        require(sha((HERE/path).read_bytes())==digest,'historical pin '+path)
    old=json.loads((VERIFICATION/'concise-audit.json').read_bytes())
    for path,digest in old['source_sha256'].items():
        require(sha((BASE/path).read_bytes())==digest,'prior source '+path)
    env=os.environ.copy()
    env.pop('LEAN_SRC_PATH',None)
    libs=[BASE/'.lake/build/lib/lean']
    libs+=[d/'.lake/build/lib/lean' for d in sorted((BASE/'.lake/packages').iterdir())
           if (d/'.lake/build/lib/lean').is_dir()]
    paths=[str(p) for p in libs]+[str(UP),(UP/'lean_path.txt').read_text().strip()]
    env.update(LEAN_SYSROOT=str(LEAN),LEAN_NUM_THREADS='1',LEAN_PATH=':'.join(paths))
    ret=subprocess.run([str(LEAN/'bin/lean'),'-s','131072','-DwarningAsError=true','--stdin'],
                       input=src,cwd=UP,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if ret.returncode:
        print('\n'.join(x for x in ret.stdout.splitlines() if 'error' in x)[:2100])
        print(ret.stdout[-2000:])
    ret.check_returncode()
    return ret.stdout





NS='Concise.LogicalStrength.'
PROMISES=('verified-bit','first-step and all radial fixed-state','finite-depth')

def sources(p):
    src=(HERE/'Strength.lean').read_text()
    require(not re.search(r'\b(sorry|axiom|admit|unsafe|partial|native_decide|implemented_by|extern|import)\b',src),'source')
    roots={}
    for i,line in enumerate(src.splitlines(),1):
        if line.startswith(('def ','theorem ')):
            kind,name,*_=line.split()
            require(NS+name not in roots,'duplicate')
            roots[NS+name]=dict(kind='theorem' if kind=='theorem' else 'definition',line=i)
    links={n:NS+f'raw{i:02d}' for i,group in enumerate(p['forms'],1) for n in group}
    require(len(links)==162 and all(roots[k]['kind']=='definition' for k in links.values()),'exact signatures')
    reduced=src.split('def reduced : Prop :=')[1].split('/--')[0]
    retained=sorted(NS+n for n in re.findall(r'raw\d\d',reduced))
    require(len(retained)==22 and len(set(retained))==22, 'retained propositions')
    return dict(names=roots,targets=links,retained=retained)

def make_source(p):
    sig=sources(p)
    prior=p['previous']
    nproofs=prior['theorems']+sum(v['kind']=='theorem' for v in sig['names'].values())
    roots=sorted(set(dict(prior['axes']))|sig['names'].keys())
    start,audit=p['priorInput'].split('/-! Construct a new',1)
    audit='/-! Construct a new'+audit
    new=(HERE/'Strength.lean').read_text()
    owner='    if ('+chr(96)+NS[:-1]+').isPrefixOf n then some '+chr(96)+'Strength else\n'
    mark='    if ('+chr(96)+'Concise.HelperLogic).isPrefixOf n'
    audit=audit.replace(mark,owner+mark)
    audit=re.sub(r'private def directRoot := .*','private def directRoot := '+chr(96)+NS+'nine_exact',audit)
    names=', '.join(chr(96)+n for n in roots)
    audit=re.sub(r'  let names : Array Name := #\[[^\n]+','  let names : Array Name := #['+names+']',audit)
    audit=audit.replace('proofs.size == 208 && types.size == 217',
                        f'proofs.size == {nproofs} && types.size == {len(roots)}')
    pairs=', '.join('('+chr(96)+n+', '+chr(96)+m+')' for n,m in sorted(sig['targets'].items()))
    compare="""
  let mut matchesExact := #[]
  let rawPairs : List (Name × Name) := [PAIRS]
  for (old,n) in rawPairs do
    let some (.thmInfo prior) := env.checked.get.find? old | throwError "Missing historical helper {old}"
    let some (.defnInfo v) := env.checked.get.find? n | throwError "Missing exact signature {n}"
    unless prior.levelParams.length == v.levelParams.length do throwError "Different universes {n}"
    let base := prior.type.instantiateLevelParams prior.levelParams (v.levelParams.map Level.param)
    unless v.type == mkSort .zero do throwError "Wrong sort at {n}"
    unless base == v.value do
      unless n == `Concise.LogicalStrength.raw24 do throwError "Unexpected spelling change at {n}"
      let fact := `Concise.LogicalStrength.raw24._proof_1
      let some (.thmInfo hp) := env.checked.get.find? fact | throwError "No extracted numeral proof"
      let restored := v.value.replace fun e =>
        if e.isAppOf fact then some (mkAppN hp.value e.getAppArgs).headBeta else none
      unless base == restored do throwError "Changed formula after restoring the numeral proof"
      liftTermElabM do
        unless ← Meta.isDefEq base v.value do throwError "Not definitionally equal at {n}"
      IO.println "Restored one factored Fin numeral proof for structural comparison"
    matchesExact := matchesExact.push (toJson #[toJson old.toString,toJson n.toString])
  IO.println s!"Compared {matchesExact.size} original equality statements including all binders"
""".replace('PAIRS',pairs)
    audit=audit.replace('  let mods := (names.filterMap',compare+'  let mods := (names.filterMap')
    audit=audit.replace('("axes", Json.arr axisAudit)','("axes", Json.arr axisAudit), ("exactChecks", Json.arr matchesExact)')
    return start+'\n'+new+'\n'+audit.replace('HELPER_REPORT','LOGIC_REPORT')

def parse(prior,text,out):
    src=sources(prior)
    signatures={}
    reports=[]
    log=[]
    for line in out.splitlines():
        if line.startswith(('Concise.','@Concise.')):
            name=line.split()[0].lstrip('@').split('.{')[0]
            require(name not in signatures,'duplicate signature '+name)
            signatures[name]=[line]
        elif line.startswith(' '):
            signatures[name].append(line)
        elif line.startswith('LOGIC_REPORT '):
            reports.append(json.loads(line[len('LOGIC_REPORT '):]))
        elif line.strip():
            log.append(line)
    require(set(signatures)==set(prior['targets']),'historical signatures')
    actual={n:'\n'.join(lines).strip() for n,lines in signatures.items()}
    changed=[n for n,v in actual.items() if v!=prior['rows'][n]['statement'].strip()]
    require(not changed,'historical printer mismatch '+str(changed[:8]))
    a,=reports
    require(a['imports']==a['trust']==0 and 'Corrupted proof rejected' in log,'kernel checks')
    require(len(a['axes'])==217+len(src['names']) and all(not axes for _,axes in a['axes']),'root axiom reports')
    memberships=[l for l in log if ' memberships each ' in l]
    require(len(memberships)==3 and all(any(l.startswith(f"Verified {a['proofs']} {tag} memberships each")
            for l in memberships) for tag in PROMISES),'recording scope')
    require(set(a['legacy']).isdisjoint(prior['old'].keys()),'unsupported old proof use')
    a.update(control_rejected=True,input_sha256=sha(text.encode()),memberships=memberships,
             newly_proved=[],proved_iff=prior['previous']['proved_iff'],reproduced=actual,selection=src,prior=PIN,
             sources={f:sha((HERE/f).read_bytes()) for f in ('Strength.lean','replay_logic.py')})
    return {'logic-input.txt':text,'logic-replay.log':'\n'.join(log)+'\n',
            'logic-audit.json':dump(a)}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save',action='store_true')
    args=parser.parse_args()
    p=baseline()
    text=make_source(p)
    print('Replay input',sha(text.encode()),flush=True)
    results=parse(p,text,run(text,p))
    print(results['logic-replay.log'],end='')
    for f,body in results.items():
        if args.save:
            (HERE/f).write_text(body)
        else:
            require((HERE/f).read_text()==body,'changed saved evidence '+f)

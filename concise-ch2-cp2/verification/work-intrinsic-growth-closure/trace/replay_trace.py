"""Replay the 18 historical trace results after exact proof-only substitution."""
import argparse, json, re, io, zipfile, os, subprocess, hashlib
from pathlib import Path
from collections import Counter
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
VERIFICATION=ROOT.parent
BASE=VERIFICATION.parent
UP=VERIFICATION/'work-intrinsic-script-limits'
LEAN=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
PIN='41882d44274fba619c3ca3753d7ee88e9573ba3c204c9c594d6ff3efc1cdcab6'
LOCAL='5c1cbe3b61832c5c291318587832b7eb61ccadf34a9638a6096b4351aafbb44d'
MOTION='83e88c6764fad687130ceaec9ab4936bb33ac20f6234b7acd53fe7d4a84b9714'
PAIRED='2d3661bd9a689651d0e9026d1630a5b4c9b879f705cb280d2e6b4d082b1f8e41'

def sha(data): return hashlib.sha256(data).hexdigest()
def require(ok,message):
    if not ok: raise ValueError(message)
def dump(data): return json.dumps(data,ensure_ascii=False,indent=1)+'\n'

def baseline():
    src=(ROOT/'PairExpansion.zip').read_bytes()
    require(sha(src)==PIN,'pair expansion archive')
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
    require(sha(paired)==PAIRED,'paired recovery archive')
    with zipfile.ZipFile(io.BytesIO(paired)) as z:
        def read(path): return z.read('work-intrinsic-paired-recovery/'+path)
        pins=json.loads(read('legacy/legacy-pins.json'))
        require(sha(read('energy/energy-input.txt'))==pins.pop('../energy/energy-input.txt'),'prior input')
        old=json.loads(read('remaining-axioms.json'))['rows']
        rows=json.loads(read('candidates.json'))['residual']
        excluded=read('forbidden.txt').decode().split()
    names=sorted(n for n,r in old.items() if r['type'])
    require(len(old)==2718 and len(names)==2416,'prior count')
    require(all(sorted(old[n]['full'])==rows[n]['axioms'] for n in names),'historical rows')
    return dict(template=template,repair=repair,types=types,pins=pins,names=names,old=old,rows=rows,excluded=excluded)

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




NS='Concise.TraceRepair.'
PROMISES=('verified-bit','first-step and all radial fixed-state','finite-depth')

def sources(p):
    text=(HERE/'Trace.lean').read_text()
    require(not re.search(r'\b(sorry|axiom|admit|unsafe|partial|native_decide|implemented_by|extern|import)\b',text),'source')
    require(re.findall(r'^namespace (\S+)$',text,re.M)==[NS[:-1]],'namespace')
    src=p['types']['selection']
    names={}
    proofs={}
    for i,line in enumerate(text.splitlines(),1):
        if line.startswith(('theorem ','def ')):
            n=NS+line.split()[1]
            require(n not in names,n)
            names[n]=dict(line=i,kind='theorem' if line.startswith('theorem ') else 'definition')
            if 'formerType%' in line:
                old=line.split('formerType% ')[1].split()[0]
                require(old not in proofs and n.startswith(NS+'proof'),old)
                idx=int(n[len(NS+'proof'):])
                require(src['inspect'][old]=='Concise.TypeRepair.inspect'+str(idx) and
                        p['types']['reproduced'][old].strip()==p['rows'][old]['statement'].strip(),old)
                proofs[old]=n
    require(len(names)==26 and len(proofs)==18 and set(proofs.values())==
            {NS+'proof'+str(i) for i in range(10,28)},'coverage')
    require(set(proofs)=={n for n in src['inspect'] if '._simp_' not in n},'historical scope')
    deps={row['root']:set(row['deps']) for row in p['types']['paths']}
    needed=set().union(*(deps[src['inspect'][n]] for n in proofs))
    prior={n:m for n,m in src['replacements'].items() if n in needed}
    require(len(prior)==17 and 'Nat.div_lt_self' in prior and
            sum('TraceProof._mutual._proof_' in n for n in prior)==16,'prior trace repairs')
    return dict(proofs=proofs,earlier=prior,names=names)

def make_source(p):
    src=sources(p)
    earlier=src['earlier']
    repairs={**earlier,**src['proofs']}
    roots=sorted(set(src['names'])|repairs.keys())
    proofs=sum(v['kind']=='theorem' for v in src['names'].values())+len(repairs)
    template=p['template']
    header=template[:template.index('section\nset_option format.width')]
    original='section\nset_option format.width 120\nset_option pp.universes true\n'
    original+='\n'.join('#check @'+n for n in sorted(src['proofs']))+'\nend\n'
    body=re.sub(r'^import .*\n','',p['repair'],flags=re.M)
    body=body.split('/- The following declarations expose historical types')[0]+'end Concise.TypeRepair\n'
    body+='\n'+(HERE/'Trace.lean').read_text()+'\n'
    audit=template[template.index('/-! Construct a new'):]
    owner='    if ('+chr(96)+NS[:-1]+').isPrefixOf n then some '+chr(96)+'Trace else\n'
    mark='    if ('+chr(96)+'Concise.TypeRepair).isPrefixOf n'
    audit=audit.replace(mark,owner+mark)
    audit=re.sub(r'private def directRoot := .*','private def directRoot := '+chr(96)+NS+'proof18',audit)
    names=', '.join(chr(96)+n for n in roots)
    audit=re.sub(r'  let names : Array Name := #\[[^\n]+','  let names : Array Name := #['+names+']',audit)
    pairs=', '.join('('+chr(96)+n+', '+chr(96)+m+')' for n,m in sorted(repairs.items()))
    audit=re.sub(r'private def repairs : .*','private def repairs : List (Name × Name) := ['+pairs+']',audit)
    audit=re.sub(r'private def inspectPairs : .*','private def inspectPairs : List (Name × Name) := []',audit)
    audit=re.sub(r'private def intact : .*','private def intact : List Name := []',audit)
    audit=audit.replace('proofs.size == 75 && types.size == 102',
                        f'proofs.size == {proofs} && types.size == {len(roots)}')
    audit=audit.replace('TYPE_REPORT','TRACE_REPORT')
    return header+original+body+audit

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
        elif line.startswith('TRACE_REPORT '):
            reports.append(json.loads(line[len('TRACE_REPORT '):]))
        elif line.strip():
            log.append(line)
    require(set(signatures)==set(src['proofs']),'historical signatures')
    actual={n:'\n'.join(lines).strip() for n,lines in signatures.items()}
    changed=[n for n,v in actual.items() if v!=prior['rows'][n]['statement'].strip()]
    require(not changed,'historical printer mismatch '+str(changed[:8]))
    a,=reports
    require(a['imports']==a['trust']==0 and 'Corrupted proof rejected' in log,'kernel checks')
    require(len(a['axes'])==61 and all(not axes for _,axes in a['axes']),'root axiom reports')
    memberships=[l for l in log if ' memberships each ' in l]
    require(len(memberships)==3 and all(any(l.startswith(f"Verified {a['proofs']} {tag} memberships each")
            for l in memberships) for tag in PROMISES),'recording scope')
    require(set(a['legacy']).isdisjoint(prior['old'].keys()-src['proofs'].keys()),'unsupported old proof use')
    a.update(control_rejected=True,input_sha256=sha(text.encode()),memberships=memberships,
             newly_proved=sorted(src['proofs']),reproduced=actual,selection=src,prior=PIN,
             sources={f:sha((HERE/f).read_bytes()) for f in ('Trace.lean','replay_trace.py')})
    return {'trace-input.txt':text,'trace-replay.log':'\n'.join(log)+'\n',
            'trace-audit.json':dump(a)}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save',action='store_true')
    args=parser.parse_args()
    p=baseline()
    text=make_source(p)
    print('Replay input',sha(text.encode()),flush=True)
    results=parse(p,text,run(text,p))
    print(results['trace-replay.log'],end='')
    for f,body in results.items():
        if args.save:
            (HERE/f).write_text(body)
        else:
            require((HERE/f).read_text()==body,'changed saved evidence '+f)

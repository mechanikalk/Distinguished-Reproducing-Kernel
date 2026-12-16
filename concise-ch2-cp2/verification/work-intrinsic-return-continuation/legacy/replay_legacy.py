"""Reconstruct the checked input from the pinned previous archive and this supplement."""
from pathlib import Path
import argparse, io, hashlib, json, os, re, subprocess, zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PIN = '87d59dd1a895809dd6bac0983a65c8df78fdfab07d975789b4d706a1c3cd6fed'
NS = 'Concise.Front.Recovery.'
def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def sha(b):
    return hashlib.sha256(b).hexdigest()


def history():
    b=(ROOT/'ReturnSym.zip').read_bytes()
    require(sha(b)==PIN,'parent')
    for module,child in [('symmetric','Norm'),('normalization','Geo'),('geometry','Rigid'),('rigidity',None)]:
        prefix='work-intrinsic-return-'+module+'/'
        with zipfile.ZipFile(io.BytesIO(b)) as f:
            if module=='symmetric':
                old=json.loads(f.read(prefix+'sym-history.json'))['classes']
            if child is None:
                return old,f.read(prefix+'legacy/legacy-input.txt').decode(),json.loads(f.read(prefix+'legacy/legacy-audit.json'))['targets']
            b=f.read(prefix+'Return'+child+'.zip')
def assemble():
    old,src,tar = history()
    ns='Concise.Front.Filter.'
    raw=[l.split() for l in (HERE/'targets.txt').read_text().splitlines()]
    require([n for _,n,_,_ in raw]==sorted(n for n,c in old.items() if c=='open_filtered'),'names')
    require([int(i) for i,_,_,_ in raw]==list(range(1,154)),'ordering')
    terms,chosen,ws,results=[],[],[],[]
    targets={n:v for n,v in tar.items() if v[1]!='open_filtered'}
    aliases={1:'h001',2:'three h001',3:'four h001',4:'product h001',5:'power h001',6:'zpower h001',7:'cast h001',15:'productNonzero h079 h042',16:'starNonzero h001 h111',49:'cons h040 h046'}
    for idx,n,k,lvl in raw:
        i=int(idx); key=int(k)
        t=f't{i:03d}'
        targets[n]=[ns+t,old[n]]
        terms.append('def '+t+' : Prop := oldType% '+n)
        item=t+('.{'+lvl+'}' if lvl!='-' else '')
        ws.append(item)
        if i==key and (key not in aliases or key==1):
            chosen.append((i,item))
        results.append(aliases.get(key,f'h{key:03d}'))
    code=(HERE/'Rules.lean').read_text().replace('-- INSERT TERMS','\n'.join(terms))
    def conj(xs): return ' ∧\n    '.join(xs)
    arithmetic=[(int(i),int(k)) for i,n,k,l in raw if int(k)<=7]
    require(len(arithmetic)==119,'arithmetic targets')
    summary='def arithmetic : Prop :=\n    '+conj([f't{i:03d}.{{u}}' for i,k in arithmetic])+'\n\n'
    summary+='theorem arithmetic_iff : t004.{u} ↔ arithmetic.{u} := by\n  refine ⟨?_,fun h => h.2.2.2.1⟩\n  intro law\n  have h001 : t001.{u} := recover law\n'
    summary+='  exact ⟨'+',\n    '.join(aliases[k] for i,k in arithmetic)+'⟩\n\n'
    summary+='def filtered : Prop :=\n    '+conj(ws)+'\n\n'
    summary+='def selected : Prop :=\n    '+conj([t for i,t in chosen])+'\n\n'
    summary+='theorem extend (h : selected) : filtered := by\n  obtain ⟨'+','.join(f'h{i:03d}' for i,t in chosen)+'⟩ := h\n'
    summary+='  exact ⟨'+',\n    '.join(results)+'⟩\n\n'
    summary+='theorem restrict (h : filtered) : selected := by\n  obtain ⟨'+','.join(f'h{i:03d}' if (i,w) in chosen else '_' for i,w in enumerate(ws,1))+'⟩ := h\n'
    summary+='  exact ⟨'+','.join(f'h{i:03d}' for i,t in chosen)+'⟩\n\n'
    summary+='''theorem joint : selected ↔ filtered ∧ Recovery.derivation ∧ Recovery.complete ∧ residual := by
  constructor
  · intro h
    have full := extend h
    obtain ⟨'''+','.join(f'h{i:03d}' if i in (36,47,111) else '_' for i in range(1,154))+'''⟩ := full
    exact ⟨extend h,(Recovery.reduction.mp ⟨⟨h036,h111⟩,h047⟩).2⟩
  exact fun h => restrict h.1
'''
    code=code.replace('-- INSERT SUMMARY',summary)
    names=[ns+n for n in re.findall(r'^(?:def|theorem) (\w+)',code,re.M)]
    src=src.replace('end Concise.Front.Recovery','end Concise.Front.Recovery\n'+code)
    src=re.sub(r'  let roots := .*','  let roots := ("'+' '.join(names)+'".splitOn " ").toArray.map String.toName',src)
    bound='  let boundaries : List (Name × Name) := #['+', '.join('('+chr(96)+n+', '+chr(96)+m+')' for n,(m,c) in targets.items())+'].toList'
    src=re.sub(r'  let boundaries : List .*',bound,src)
    src=src.replace('  let mut pending := supported ++ roots ++','  let mut pending := supported ++ roots ++ boundaries.toArray.map Prod.snd ++')
    src=re.sub(r'  for n in \[.Concise.Front.Recovery.search.*','  for n in ['+', '.join(chr(96)+ns+n for n in ['recover','arithmetic_iff','extend','joint'])+'] do',src)
    return src,names,targets

def run(src):
    verification=ROOT.parent
    base=verification.parent
    up=verification/'work-intrinsic-script-limits'
    lean=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
    for path,d in json.loads((verification/'concise-audit.json').read_bytes())['source_sha256'].items():
        require(sha((base/path).read_bytes())==d,'prior source '+path)
    env=os.environ.copy()
    env.pop('LEAN_SRC_PATH',None)
    libs=[base/'.lake/build/lib/lean']+[d/'.lake/build/lib/lean' for d in sorted((base/'.lake/packages').iterdir())
           if (d/'.lake/build/lib/lean').is_dir()]
    paths=[str(p) for p in libs]+[str(up),(up/'lean_path.txt').read_text().strip()]
    env.update(LEAN_SYSROOT=str(lean),LEAN_NUM_THREADS='1',LEAN_PATH=':'.join(paths))
    ret=subprocess.run([str(lean/'bin/lean'),'-s','131072','-DwarningAsError=true','--stdin'],
                       input=src,cwd=HERE,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if ret.returncode:
        print(ret.stdout[:3100])
    ret.check_returncode()
    return ret.stdout

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--save',action='store_true')
    args=parser.parse_args()
    text, names, targets=assemble()
    out=run(text).splitlines()
    logs=[l for l in out if not l.startswith('LEGACY ') and l.strip()]
    print('\n'.join(logs))
    docs=[json.loads(l[7:]) for l in out if l.startswith('LEGACY ')]
    require(len(docs)==1,'single replay')
    doc=docs[0]
    doc.update(input_sha256=sha(text.encode()),targets=targets,archive=PIN,newly_proved=[])
    require([n for n,k,t,a in doc['roots'] if not a]==names,'axiom lists')
    for f,b in [('legacy-input.txt',text),('legacy-audit.json',json.dumps(doc,indent=1,sort_keys=True,ensure_ascii=False)+'\n'),
                ('legacy-replay.log','\n'.join(logs)+'\n')]:
        if args.save:
            (HERE/f).write_text(b)
        require((HERE/f).read_text()==b,'recheck '+f)

if __name__=='__main__':
    main()

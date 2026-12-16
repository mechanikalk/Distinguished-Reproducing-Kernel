"""Single guarded standalone kernel comparison. No Lake, project imports or builds."""
import csv
import gzip
import json
import os
import re
import resource
import shutil
import sys
import tempfile
import time
import hashlib
from pathlib import Path
from verify_exact import HERE, ROOT, LEAN, NS, budget, digest, guard, make_source, require

OLD = ROOT.parent / 'work-intrinsic-return-row-orbit'
OUT = HERE / 'standalone'
MODS = ['SignedFlipMotion','SignedFlipGrid','SignedFlipReturn','SignedExactBridge','SignedExactSelection']
EXE = LEAN/'bin/lean'
ALLOC, RSS = 1536, 2560

def check_files():
    sums=(OLD/'SHA256SUMS').read_bytes()
    require(digest(sums)=='7accbc4ca9798c817430581ba783bb2310b153a5c5348efef7985a97eca70b81','archive changed')
    pins=dict(row.split('  ',1)[::-1] for row in sums.decode().splitlines())
    for name in ['kernel-terms.gz','premise-check.txt','kernel-check.txt','audit.json.gz']:
        with (OLD/name).open('rb') as fp:
            require(hashlib.file_digest(fp,'sha256').hexdigest()==pins[name],name)
    require(digest(EXE.read_bytes())=='b48bc5ab229bd8b320a224b87e20fc428dba6fa8a1c054bd4fa6def846e19997',
            'wrong compiler for saved proof format')
    return pins

def assemble():
    exact,expected=make_source()
    require((OUT/'Exact.lean').read_text()==exact,'stale standalone source')
    sections=[]
    local={}
    for m in MODS:
        src=(HERE/(m+'.lean')).read_text()
        if m=='SignedExactBridge':
            # Only the new connections. Do not pull in the full signed tower.
            src=src[:src.index('/-- Compare a rescaled')] + src[src.index('/-- Recover both inputs'):]
            src=src[:src.index('#print axioms')] + src[src.index('#print axioms hs_exact_marked_cycle'):]
        src=re.sub(r'\A(?:import [\w.]+\n)+','',src)
        require(src.count('namespace '+NS+'\n')==1,m)
        names=re.findall(r'^theorem (hs_\w+)',src,re.M)
        require(names==re.findall(r'^#print axioms (\w+)',src,re.M),m)
        for name in names:
            full=NS+'.'+name
            local[full]=m
            expected.append(full)
        sections.append(src)
    body='\n'.join(sections)
    require(len(set(expected))==len(expected),'duplicate roots')
    require(not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|run_cmd|extern|partial|implemented_by|import)\b|#(?:eval|reduce)',body),'unexpected command')
    checker=(OLD/'premise-check.txt').read_text()
    # Use the archived kernel replay, constructor checks and telescope classifier exactly.
    def span(a,b):
        return checker[checker.index(a):checker.index(b,checker.index(a))]
    helpers=span('open Lean\n\nprivate def named','private def directRoot')
    replay=span('  let start ← mkEmptyEnvironment 0','  let mut records :=')
    classify=span('  let mut records :=','  IO.FS.writeFile "binders.json"')
    classify=classify.replace('let some (.thmInfo h)', 'let some h').replace('n.toString, Json.arr args, named target.getUsedConstantsAsSet.toList','n.toString, toJson (kindOf h), Json.arr args')
    # Apply the old recording checker to every theorem in this NEW closure.
    code=(OLD/'kernel-check.txt').read_text()
    record=code[code.index('  let mut rowEnv :='):code.index('  -- Check both original tables together')]
    template=(HERE/'bridge-check.txt').read_text().replace('-- RECORD',record)
    header,footer=template.split('-- PROOFS BELOW')
    header=header.replace('-- KERNEL FUNCTIONS',helpers)
    footer=footer.replace('-- REPLAY',replay).replace('-- COUNT PREMISES',classify)
    imports=['Lean.Replay','Lean.Elab.Command','Lean.Util.FoldConsts','Lean.Namespace']
    source=exact.replace('import Init\n',''.join('import '+m+'\n' for m in imports),1)+'\n'+header+'\n'+body+'\n'+footer
    require(len(source.encode())<220000 and re.findall('^import (.*)',source,re.M)==imports,'not standalone')
    # Choose only the dependency closure of providers used by this comparison.
    with gzip.open(OLD/'audit.json.gz') as f:
        entries={n:(m,k,d) for n,m,k,s,d in json.load(f)['entries']}
    with (HERE/'uses.tsv').open() as f:
        needed={r['identifier'] for r in csv.DictReader(f,delimiter='\t')
                if r['consumer'] in MODS and r['identifier'].split('.')[-1] in body}
    tokens=set(re.findall(r"\b[\w']+\b",body))
    for n in entries:
        if n.startswith('Concise.') and n.split('.')[-1] in tokens and len(n.split('.')[-1])>2:
            needed.add(n)
    done=set()
    todo=list(needed)
    while todo:
        n=todo.pop()
        if n in done:
            continue
        done.add(n)
        todo.extend(entries[n][2])
    require(len(done)<13000,'unexpected archive closure')
    return source,expected,local,sorted(done)

def run(source,expected,load):
    budget()
    guard.check(os.getpid())
    guard.LEAN_MB,guard.RSS_MB=ALLOC,RSS
    with tempfile.TemporaryDirectory(prefix='concise-bridge-') as t:
        tmp=Path(t)
        with gzip.open(OLD/'kernel-terms.gz','rb') as a,(tmp/'proofs').open('wb') as b:
            shutil.copyfileobj(a,b)
        (tmp/'Bridge.lean').write_text(source)
        (tmp/'load').write_text('\n'.join(load))
        (tmp/'roots').write_text('\n'.join(expected))
        saved=Path.cwd()
        try:
            os.chdir(tmp)
            print('Normal preflight. Starting monitored standalone check.',flush=True)
            with tempfile.TemporaryFile('w+b') as log:
                out=os.dup(1)
                try:
                    os.dup2(log.fileno(),1)
                    rc=guard.main(str(EXE),['-DwarningAsError=true','-R',str(tmp),str(tmp/'Bridge.lean')])
                finally:
                    os.dup2(out,1)
                    os.close(out)
                log.seek(0)
                lines=log.read().decode().splitlines()
                print('\n'.join(line for line in lines if 'does not depend on any axioms' not in line)[:12500],flush=True)
        finally:
            os.chdir(saved)
        peak=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / (1024**2 if sys.platform=='darwin' else 1024)
        print(f'Child peak RSS {peak:.1f} MiB',flush=True)
        require(rc==0,'standalone comparison failed')
        return json.loads((tmp/'report.json').read_text()),peak

def main():
    require(sys.argv[1:] in [[],['--run'],['--source'],['--run','--wait-normal']],'use --run [--wait-normal], --source or no option')
    pins=check_files()
    source,expected,local,load=assemble()
    key={'source':digest(source.encode()),'archived_terms':pins['kernel-terms.gz'],
         'loaded':digest('\n'.join(load).encode()),'roots':expected,'compiler':digest(EXE.read_bytes()),
         'threads':1,'allocation_mib':ALLOC,'rss_guard_mib':RSS}
    print('Standalone bridge',len(expected),'declarations,',len(load),'earlier dependencies',key['source'],flush=True)
    if '--source' in sys.argv:
        return
    write='--run' in sys.argv
    path=OUT/'bridge-receipt.json'
    if write:
        if '--wait-normal' in sys.argv:
            # Only wait BEFORE any Lean launch. Never restart after a guard stop.
            ready=0
            for _ in range(60):
                try:
                    guard.check(os.getpid())
                    ready+=1
                except guard.Stopped as exc:
                    if 'pressure is elevated' not in str(exc):
                        raise
                    ready=0
                if ready>=3:
                    break
                time.sleep(2)
            else:
                raise guard.Stopped('No sustained normal pressure in 120 seconds. No launch.')
        result,peak=run(source,expected,load)
        receipt={'input':key,'peak_mib':round(peak,1),'result':result}
    else:
        receipt=json.loads(path.read_text())
        require(receipt['input']==key,'stale bridge receipt')
        result=receipt['result']
    total,extra,registered,records=result
    require(total>=registered>=sum(k=='theorem' for _,k,_ in records),'recording count')
    require({r[0] for r in records}==set(expected),'wrong root inventory')
    inventory=['name\tkind\touter_binders\tproposition_arguments\targument_names\taxioms']
    for n,kind,args in records:
        premises=[x[0] for x in args if x[1]]
        inventory.append('\t'.join([n,kind,str(len(args)),str(len(premises)),','.join(premises),'[]']))
        if n.endswith(('.hs_exact_witness','.hs_exact_selected_model')):
            require(not args and kind=='theorem',n)
        if n.endswith(('.hs_exact_select','.hs_exact_datum')):
            require([x[2] for x in args if x[1]]==['Concise.ContactInput.datum'],n)
    files={path:json.dumps(receipt,sort_keys=True,separators=(',',':'))+'\n',
           OUT/'bridge-premises.tsv':'\n'.join(inventory)+'\n'}
    for p,data in files.items():
        if write:
            p.write_text(data)
        require(p.read_text()==data,p.name)
    print('Trust zero replay:',total,'declarations,',extra,'additional generated recursors.',
          len(records),'roots,',registered,'theorem recordings, no axioms or quotient primitives. Peak',receipt['peak_mib'],'MiB.')

if __name__=='__main__':
    try:
        main()
    except guard.Stopped as exc:
        print('Guard stopped the standalone check.',exc,file=sys.stderr)
        sys.exit(75)

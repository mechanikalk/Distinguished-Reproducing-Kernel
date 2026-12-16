"""Compile separate modules in order. Never starts Lake or parallel Lean jobs."""
import argparse
import gzip
import hashlib
import json
import os
import re
import resource
import shutil
import sys
from pathlib import Path
from tools import lean_guard as guard
from tools.reports import OUT, save
from tools.plan import ROOT, need, sha, MAIN, ALIAS

LEAN = Path(os.environ.get('MODULAR_LEAN',Path.home()/'.elan/manual-toolchains/lean-4.29.1-direct/bin/lean'))
COMPILER = 'b48bc5ab229bd8b320a224b87e20fc428dba6fa8a1c054bd4fa6def846e19997'
ARCHIVE = '8bc7b50009cb3c5e6db950c0c695582399ad5272c2b3db24929ca1f7d237dd33'
UNPACKED = '74eac5af1451f89f00b838cc9532b284a4b5eff385c874b8f7c281347d555490'
SUPPLIERS = '573dd9cd7f6356c794454e94543b86346f1847fdeeb7f07913439f679d8e8390'
BUILD = ROOT/'.build'/'compact'
BUDGET = 10_000_000_000 // (1024**2)
CHAPTERS = 'Datum ProofLoader Foundations Selection Signs Opposites Rows Arithmetic Geometry Recording Reconstruction Comparison Joint Fold History Witness Construction Model Response'.split()
FLAGS = ['-DElab.async=false','-DwarningAsError=true','-DmaxErrors=60','-DmaxHeartbeats=10000000','-DmaxRecDepth=8192']


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def prepare():
    need(digest(LEAN)==COMPILER,'wrong Lean executable')
    raw=ROOT/'support/terms.gz'
    need(digest(raw)==ARCHIVE,'wrong proof data')
    target=BUILD/'proofs'
    if not target.exists() or digest(target)!=UNPACKED:
        with gzip.open(raw) as f, target.open('wb') as g:
            shutil.copyfileobj(f,g)
    need(digest(target)==UNPACKED, 'bad proof data')
    manifest=ROOT/'support/inputs.tsv'
    need(digest(manifest)==SUPPLIERS,'changed support inventory')
    inputs={}
    for row in manifest.read_text().splitlines():
        stage,n=row.split('\t')
        inputs.setdefault(stage,set()).add(n)
    need(sum(map(len,inputs.values()))==len(set.union(*inputs.values()))==5901,'supply counts')
    for key,ns in inputs.items():
        if ns:
            (BUILD/(key+'.names')).write_text('\n'.join(sorted(ns)))
    guard.LEAN_MB = guard.RSS_MB = BUDGET
    os.environ['LEAN_PATH']=str(BUILD)


def build(mod,cache,fd,fresh):
    source=(ROOT/(mod+'.lean')).read_bytes()
    deps=re.findall(r'^import ([\w.]+)$',source.decode(),re.M)
    include=re.findall('^run_cmd ProofLoader.load "([a-zA-Z]+)"$',source.decode(),re.M)
    opts=[COMPILER,ARCHIVE,FLAGS,sha(source),[cache[d] for d in deps if d in CHAPTERS],
          [digest(BUILD/(n+'.names')) for n in include]]
    sig=sha(json.dumps(opts).encode())
    out=BUILD/(mod+'.olean')
    tag=BUILD/(mod+'.json')
    if not fresh and tag.exists() and out.exists() and json.loads(tag.read_text())==[sig,digest(out)]:
        cache[mod]=sig
        print('Unchanged',mod,flush=True)
        return
    (BUILD/(mod+'.lean')).write_bytes(source)
    print('Checking',mod,flush=True)
    cmd=guard.command(str(LEAN),[*FLAGS,'-R','.', '-o',out.name,mod+'.lean'])
    code=guard.supervise(cmd,fd)
    need(code==0,'failed at '+mod)
    tag.write_text(json.dumps([sig,digest(out)]))
    cache[mod]=sig


def endpoints():
    roots = []
    for row in (ROOT/'source-map.tsv').read_text().splitlines()[1:]:
        roots.append(ALIAS+row.split('\t')[1])
    for mod in ('Datum','Construction','Joint','Fold','Model','Rows','Comparison','History','Response'):
        src=(ROOT/(mod+'.lean')).read_text()
        names=re.findall(r'^(?:theorem|def) (\w+)',src,re.M)
        roots.extend(('Concise.ContactInput.' if mod=='Datum' else ALIAS)+n for n in names)
    need(len(roots)==len(set(roots)), 'duplicate roots')
    groups={
        'selection': MAIN, 'arithmetic':('hs_exact_arithmetic',),
        'geometry':('hs_exact_geometry',),'direct_entry':('hs_direct_entry',),
        'existence':('hs_direct_datum',),'single_entry':('hs_single_entry_iff',),
        'recovery':('hs_shared_recover',),'equivalence':('hs_fold_iff',),
        'model':('hs_fold_exists',),
        'occupied_rows':('hs_occupied','hs_row_pull','hs_rows_unique'),
        'comparison':('hs_productive_iff','hs_occupied_comparison'),
        'history':('hs_course_exact','hs_ongoing_iff','hs_later'),
        'endpoint_recovery':('hs_endpoint_recover',),
        'response':('hs_response_iff',),
        'response_model':('hs_response_exists',)}
    return roots,{label:[ALIAS+n for n in ns] for label,ns in groups.items()}


def inventory(show=None):
    raw=gzip.decompress((OUT/'kernel.json.gz').read_bytes())
    save(raw,*endpoints())
    print('Saved results checked. No Lean process started.')
    if show:
        rows=json.loads(raw)[0]
        found=[r for r in rows if r[0]==show or r[0].endswith('.'+show)]
        need(len(found)==1, 'choose a unique declaration name')
        name,kind,signature,refs,_=found[0]
        print(kind,name)
        print(signature.replace(ALIAS,''))
        print(len(refs),'direct dependencies')


def audit(fd,refresh):
    roots,groups=endpoints()
    (BUILD/'roots').write_text('\n'.join(roots))
    (BUILD/'groups').write_text('\n'.join(' '.join([label,*ns]) for label,ns in groups.items()))
    shutil.copyfile(ROOT/'tools/Audit.lean', BUILD/'Audit.lean')
    print('Checking the kernel dependencies of',len(roots),'roots',flush=True)
    cmd=guard.command(str(LEAN),[*FLAGS,'-R','.', 'Audit.lean'])
    need(guard.supervise(cmd,fd)==0,'kernel replay')
    save((BUILD/'audit.json').read_bytes(),roots,groups,refresh)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    mode=p.add_mutually_exclusive_group()
    mode.add_argument('--through',choices=CHAPTERS)
    mode.add_argument('--inventory',action='store_true',help='verify saved sources and reports without Lean')
    mode.add_argument('--show',metavar='NAME',help='inspect a statement from the saved report without Lean')
    mode.add_argument('--refresh',action='store_true',help='save reports after a fresh replay')
    p.add_argument('--fresh',action='store_true',help='compile every module again')
    args=p.parse_args()
    if args.inventory or args.show:
        need(not args.fresh, 'choose either saved evidence or a fresh verification')
        inventory(args.show)
        return
    fd=guard.exclusive(guard.LOCK)
    try:
        BUILD.mkdir(parents=True,exist_ok=True)
        os.chdir(BUILD)
        prepare()
        print('One worker at most, RSS stop',BUDGET,'MiB',flush=True)
        cache={}
        for mod in CHAPTERS:
            build(mod,cache,fd,args.fresh or args.refresh)
            if mod==args.through:
                break
        if not args.through:
            audit(fd,args.refresh)
    finally:
        os.close(fd)
        mib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss/(1024**2 if sys.platform=='darwin' else 1024)
        print('Peak child RSS',round(mib,1),'MiB',flush=True)


if __name__=='__main__':
    main()

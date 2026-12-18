"""Replay the complete register with the comparison and motion recovery proofs."""
from pathlib import Path
import argparse
import gzip
import json
import os
import re
from collections import Counter

import check_register as c
import check_anchor as anchor
import check_row as row
import check_packet as packet
import check_polar as polar
import check_gauge as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'recovery'
OUT = ROOT/'verification'/'recovery'
NEW = ['RHRecovery'+k for k in 'Tests Selection Datum Boundary Closure'.split()]
GROUPS = 'axis motion tests select datum boundary hermitian four frame exists'.split()


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected recovery module')
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+prior.NEW)
    for name in NEW:
        src=(HERE/(name+'.lean')).read_text()
        imports=re.findall(r'^import ([\w.]+)$',src,re.M)
        require(imports and all(d in seen for d in imports),'unexpected import '+name)
        seen.add(name)
        decls=[]
        for i,line in enumerate(src.splitlines(),1):
            m=re.match(r'^(theorem|def) (\w+)',line)
            if m:
                kind,n=m.groups()
                ident=replay.NS+n
                require(ident not in loc,'duplicate name '+n)
                loc[ident]=('recovery/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+[NEW[-1]]


def make_driver(base,leaves):
    return prior.make_driver(base,leaves).replace('"gauge-', '"recovery-')


def run(base,replay,decls,leaves):
    fd=base.guard.exclusive(base.guard.LOCK)
    try:
        base.BUILD.mkdir(exist_ok=True,parents=True)
        os.chdir(base.BUILD)
        base.prepare()
        verify.height_data(base.BUILD)
        branches.frame_data(base.BUILD)
        driver=make_driver(base,leaves)
        roots,_=base.endpoints()
        roots.extend(decls)
        (base.BUILD/'recovery-roots').write_text('\n'.join(roots))
        (base.BUILD/'recovery-groups').write_text('\n'.join(
            label+' '+replay.NS+'recovery_'+label for label in GROUPS))
        (base.BUILD/'RecoveryCheck.lean').write_text(driver)
        print('Single worker, RSS guard',base.BUDGET,'MiB.',flush=True)
        cache={}
        for m in base.CHAPTERS:
            base.build(m,cache,fd,False)
        base.ROOT=ROOT
        base.CHAPTERS=[*base.CHAPTERS,*modules()]
        for m in modules():
            base.build(m,cache,fd,m=='RHFrameEvidence')
        base.ROOT=ROOT/'audit'
        base.CHAPTERS.append(SUPPLIER)
        base.build(SUPPLIER,cache,fd,False)
        for layer in (anchor,row,packet,polar,prior):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','RecoveryCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'recovery-audit.json').read_bytes()
    finally:
        os.close(fd)

REQUIRES = {
    'axis':'cells', 'motion':'cells ff step point', 'tests':'', 'select':'h',
    'datum':'', 'boundary':'', 'hermitian':'', 'four':'', 'frame':'', 'exists':''
}
USES = {
    'axis':'repeat_roots self_return_iff',
    'motion':'recovery_axis blank_motion blank_inverse blank_point blank_recover',
    'tests':'recovery_motion blank_criterion shear_supply',
    'select':'recovery_tests shear_tables hs_exact_equations hs_exact_criterion',
    'datum':'recovery_tests shear_input shear_transfer contact_chart',
    'boundary':'frame_missing_access frame_access_iff',
    'hermitian':'paired_scalar match_iff',
    'four':'shear_four recovery_hermitian cancel_four recovery_tests',
    'frame':'recovery_datum frame_shift frame_agree frame_origin_iff sgl_literal',
    'exists':'hs_direct_datum recovery_datum recovery_tests hs_member_rule'
}

def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('recovery/')}
    wanted={ns+'recovery_'+name for name in REQUIRES}
    require(changed==wanted and not changed & old.keys(),'module scope')
    # Lean generated one private pattern match for the cases in recovery_axis.
    owner=ns+'recovery_axis'
    helper=owner+'.match_1'
    require(len(rows)==len(data) and data.keys()==old.keys()|wanted|{helper},'missing or extra declarations')
    require(data[helper][1]=='definition' and {r[0] for r in rows if helper in r[3]}=={owner},
            'unexpected use of generated match')
    require(len(args)==len(binders) and binders.keys()==earlier.keys()|wanted,'wrong statements')
    for n,r in old.items():
        require(data[n]==r,'changed earlier declaration '+n)
    for n,a in earlier.items():
        require(binders[n]==a,'changed earlier argument '+n)
    listing=[['name','kind','module','line','proof_inputs','local_dependencies']]
    listing.append([helper[len(ns):],'generated match',loc[owner][0]+'.lean',loc[owner][1],'-','-'])
    for n in sorted(changed):
        m,line,kind=loc[n]
        _,k,sig,deps,types=data[n]
        require(k==kind=='theorem' and set(types)<=set(deps)<=data.keys(),'bad declaration '+n)
        key=n[len(ns+'recovery_'):]
        proof_args=[(v,h) for v,p,h,_ in binders[n][1] if p]
        require([v for v,h in proof_args]==REQUIRES[key].split(),'wrong assumptions '+n+repr(proof_args))
        conditions=[v+'='+h for v,h in proof_args]
        listing.append([n[len(ns):],k,m+'.lean',line,c.show(conditions),c.show(d[len(ns):] for d in deps if d in changed or d==helper)])
    require([label for label,*_ in groups]==GROUPS and set(GROUPS)==set(REQUIRES)==set(USES),'missing profile')
    for label,total,num,extra in groups:
        seen=set()
        todo=[ns+'recovery_'+label]
        while todo:
            n=todo.pop()
            if n in seen:
                continue
            seen.add(n)
            todo.extend(data[n][3])
        require(len(seen)==total and len(binders.keys()&seen)==num and 0<=extra<=generated,
                'wrong dependency count '+label)
        short={n.split('.')[-1] for n in seen}
        require(set(USES[label].split())<=short,'missing dependency '+label+
                ' '+repr(set(USES[label].split())-short))
        if label in ('axis','motion','tests','select','datum','frame'):
            require(not {'hs_direct_datum','hs_response_exists','shear_exists','Fld'} & short,
                    'model dependence '+label)
    return data,binders,table(listing)


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='a5ad184ae247b3b47543187c3c2f6d88f43095c7d685aef827f2e2a6ca22f1f9',
            'unexpected gauge checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('recovery/')}
    for name,value in prior.report(stored,before,replay).items():
        require(value==(prior.OUT/name).read_bytes(),'unverified prior evidence '+name)
    prev,oldargs,_,_,_,basebook,previous_calls=json.loads(stored)
    old={r[0]:r for r in prev}
    earlier={r[0]:r for r in oldargs}
    rows,args,groups,generated,count,book,calls=json.loads(raw)
    require(len(args)==count and calls==previous_calls,'bad theorem count or application change')
    data,binders,listing=inventory(replay.NS,locations,old,earlier,rows,args,groups,generated)
    main=list(basebook)
    main[4]=main[4][:-2]
    stats,out=c.analyze_book(book,binders,data,main,replay)
    second=dict(book[7][0])
    require(all(second.get(n)==entry for n,entry in basebook[7][0]),'lost a contact application')
    out['direct.tsv']=anchor.applied_inputs(book,binders,data,calls,replay.NS)
    out['inventory.tsv']=listing
    out['claims.tsv'],scope=prior.compare_claims(replay.NS,binders)
    scope=dict(scope,new_items={})
    sources=[HERE/(m+'.lean') for m in NEW]+[Path(__file__).resolve()]
    totals=dict(gauge_sha256=digest(stored),kernel_sha256=digest(raw),
        files={str(p.relative_to(ROOT)):digest(p.read_bytes()) for p in sources},
        modules=NEW,extra_definitions=0,generated_match_helpers=1,extra_theorems=len(REQUIRES),
        profiles=groups,certificates=book[4],direct_calls=calls,scope=scope,
        recorded_theorems=count,declarations=len(data),generated_recursors=generated,
        kinds=dict(Counter(r[1] for r in rows)),**stats)
    out['totals.json']=(json.dumps(totals,indent=2,sort_keys=True)+'\n').encode()
    return out


def save(raw,outputs):
    OUT.mkdir(parents=True,exist_ok=True)
    (OUT/'kernel.json.gz').write_bytes(gzip.compress(raw,mtime=0))
    for name,value in outputs.items():
        (OUT/name).write_bytes(value)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--inventory',action='store_true',help='validate saved evidence without Lean')
    mode.add_argument('--refresh',action='store_true',help='run Lean and replace verified evidence')
    args=parser.parse_args()
    base=verify.foundation()
    verify.height_data()
    branches.frame_data()
    import replay
    locations,leaves=local_sources(base,replay)
    raw=(gzip.decompress((OUT/'kernel.json.gz').read_bytes()) if args.inventory else
         run(base,replay,locations,leaves))
    outputs=report(raw,locations,replay)
    if args.refresh:
        save(raw,outputs)
    for name,value in outputs.items():
        require((OUT/name).read_bytes()==value,'stale recovery '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified comparison and motion recovery proofs with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

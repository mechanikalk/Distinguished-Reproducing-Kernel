"""Replay the complete register with the within-row selection proofs."""
from pathlib import Path
import argparse
import csv
import gzip
import io
import json
import os
import re
from collections import Counter

import check_register as c
import check_anchor as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'row'
OUT = ROOT/'verification'/'row'
NEW = ['RHRow'+k for k in 'Interpolate Completion Sharp Selection Return Classify Cycle Packet'.split()]
GROUPS = 'interpolate complete sharp selection restore depth return distinct classify instance gram normalized packet'.split()
MAP = ROOT/'scope'/'row.tsv'


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected row module')
    seen=set(modules()+prior.NEW)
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
                loc[ident]=('row/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+[NEW[-1]]


def make_driver(base,leaves):
    return prior.make_driver(base,leaves).replace('"anchor-', '"row-')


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
        (base.BUILD/'row-roots').write_text('\n'.join(roots))
        (base.BUILD/'row-groups').write_text('\n'.join(
            label+' '+replay.NS+'row_'+label for label in GROUPS))
        (base.BUILD/'RowCheck.lean').write_text(driver)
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
        base.ROOT=prior.HERE
        base.CHAPTERS.extend(prior.NEW)
        for m in prior.NEW:
            base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','RowCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'row-audit.json').read_bytes()
    finally:
        os.close(fd)


REQUIRES = {
 'pivot':'w xy na kk nc','interpolate':'w xy uv',
 'transpose':'face hit','transfer':'face xy hit','path':'face xy uv','complete':'face cells',
 'block':'face cells xy off','sharp':'s first second','selection':'h','restore':'face cells out live',
 'depth':'h','return':'','lift':'a b same','distinct':'s t','classify':'h','instance':'',
 'word':'','product':'w ac ca ab bd da ra ri rk rb rj',
 'quotient':'w axis ac bd ad bc ca da ab ni nj nk','gram':'w ha live13 live14 live12',
 'edges':'w ac bd ad bc','normalized':'w ha live11 live22 live33 live44 live12 live13 live14 live23 live24',
 'chord':'w pin first last pp pq','packet':'h'}
USES = {
 'interpolate':'normal_direction calibration_adjust row_pivot ap_linear',
 'complete':'row_transpose repeat_mirror row_transfer row_path row_interpolate',
 'sharp':'row_block row_complete anchor_separate act_dual hs_both_inputs',
 'selection':'row_complete anchor_selection shear_equation anchor_detect',
 'restore':'row_complete anchor_restore anchor_signed',
 'depth':'row_sharp anchor_admit',
 'return':'row_complete anchor_return anchor_actions hs_exact_criterion',
 'distinct':'row_lift anchor_links hs_face_order',
 'classify':'row_lift anchor_rival hs_exact_decode shear_shared anchor_repeat',
 'instance':'row_selection row_depth row_distinct hs_direct_datum hs_member_rule',
 'gram':'row_quotient fraction_scale gram_scale',
 'normalized':'row_quotient row_edges cycle_edge_domain cycle_live',
 'packet':'row_gram row_normalized row_chord positive_phase spoke_gauge hs_exact_criterion hs_member_rule'}
DEFS = ['RowCompletion','RowThree','RowCycle']


def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('row/')}
    wanted={ns+'row_'+name for name in REQUIRES}
    expected=wanted|{ns+k for k in DEFS}
    require(changed==expected and not changed & old.keys(),'module scope')
    require(len(rows)==len(data) and data.keys()==old.keys()|expected,'missing or extra declarations')
    require(len(args)==len(binders) and binders.keys()==earlier.keys()|wanted,'wrong statements')
    for n,r in old.items():
        require(data[n]==r,'changed earlier declaration '+n)
    for n,a in earlier.items():
        require(binders[n]==a,'changed earlier argument '+n)
    def dependency_set(root):
        queue=[root]
        seen=set()
        while queue:
            n=queue.pop()
            if n in seen:continue
            require(n in data,'missing dependency '+n)
            seen.add(n)
            queue.extend(data[n][3])
        return seen
    listing=[['name','kind','module','line','proof_inputs','local_dependencies']]
    for n in sorted(changed):
        m,line,kind=loc[n]
        _,k,sig,deps,types=data[n]
        require(k==kind and set(types)<=set(deps)<=data.keys(),'bad declaration '+n)
        conditions=[]
        if n in wanted:
            key=n[len(ns+'row_'):]
            proof_args=[(v,h) for v,p,h,_ in binders[n][1] if p]
            require([v for v,h in proof_args]==REQUIRES[key].split(),'wrong assumptions '+n+repr(proof_args))
            if key in ['selection','classify','depth','packet']:
                require(proof_args==[('h','Concise.ContactInput.datum')],'changed datum')
            conditions=[v+'='+h for v,h in proof_args]
        else:
            require(kind=='definition' and not binders.keys() & dependency_set(n),
                    'definition depends on recovery')
        listing.append([n[len(ns):],k,m+'.lean',line,c.show(conditions),c.show(d[len(ns):] for d in deps if d in changed)])
    require([label for label,*_ in groups]==GROUPS,'missing profile')
    for label,total,num,extra in groups:
        seen=dependency_set(ns+'row_'+label)
        require(len(seen)==total and len(binders.keys()&seen)==num and 0<=extra<=generated,
                'wrong dependency count '+label)
        short={n.split('.')[-1] for n in seen}
        require(set(USES[label].split())<=short,'missing dependency '+label+
                ' '+repr(set(USES[label].split())-short))
        if label!='instance':
            require(not {'hs_direct_datum','hs_response_exists','shear_exists','Fld'} & short,
                    'model dependence '+label)
        if label in ('interpolate','complete','sharp','gram','normalized','packet'):
            require(not short&{'anchor_selection','anchor_restore','anchor_return','shear_selection','row_selection'},
                    'used final selection in a separate calculation')
        if label=='packet':
            require('Concise.ContactInput.observe' not in seen,'packet depends on observation')
    return data,binders,table(listing)


def compare_claims(ns,binders):
    old,stats=c.compare_claims(ns,binders)
    require(old==(c.OUT/'claims.tsv').read_bytes(),'earlier claim map changed')
    with MAP.open() as f:
        links=list(csv.DictReader(f,delimiter='\t'))
    require(len(links)==1 and links[0]['key']=='257','wrong scope')
    names=links[0]['theorems'].split(',')
    for name in names:
        require(ns+name in binders,'missing mapped theorem '+name)
    require(names=='row_packet row_gram row_normalized row_chord row_word spoke_gauge gram_scale'.split(),
            'incomplete cycle proof')
    src=list(csv.DictReader(io.StringIO(old.decode()),delimiter='\t'))
    rows=[list(src[0])[:-2]+['row','internal_comparison','exact_source_status']]
    ids=[]
    for entry in src:
        matched=entry['key']==links[0]['key']
        if matched:
            require(entry['title']=='Four-point residual invariant' and entry['category']=='assertion'
                    and entry['internal_comparison']=='unmapped','wrong source item')
            entry['internal_comparison']='mapped'
            ids.append(entry['key'])
        rows.append(list(entry.values())[:-2]+[int(matched),entry['internal_comparison'],entry['exact_source_status']])
    require(ids==['257'],'duplicate or absent claim')
    count=Counter(r['internal_comparison'] for r in src if r['category']=='assertion')
    require(count=={'mapped':stats['mapped']+1,'unmapped':stats['unmapped']-1},'wrong coverage')
    return table(rows),dict(count,named_assertions=stats['named_assertions'],new_items=ids)


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='7726a72f2e7cd13b523d47f2d679e4df015a3d1dadb480831fd42938d0ad14f0',
            'unexpected anchor checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('row/')}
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
    out['direct.tsv']=prior.applied_inputs(book,binders,data,calls,replay.NS)
    applied=dict(book[2])
    for key in ('selection','depth','classify','packet'):
        n=replay.NS+'row_'+key
        require(n in applied and len(applied[n][0])==len(binders[n][1]),'partial result '+n)
    out['inventory.tsv']=listing
    out['claims.tsv'],scope=compare_claims(replay.NS,binders)
    sources=[HERE/(m+'.lean') for m in NEW]+[MAP,Path(__file__).resolve()]
    totals=dict(anchor_sha256=digest(stored),kernel_sha256=digest(raw),
        files={str(p.relative_to(ROOT)):digest(p.read_bytes()) for p in sources},
        modules=NEW,extra_definitions=len(DEFS),generated_match_helpers=0,extra_theorems=len(REQUIRES),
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
        require((OUT/name).read_bytes()==value,'stale row '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified within-row recovery with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

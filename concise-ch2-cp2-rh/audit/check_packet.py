"""Replay the complete register with the finite packet proofs."""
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
import check_anchor as anchor
import check_row as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'packet'
OUT = ROOT/'verification'/'packet'
NEW = ['RHPacket'+k for k in ('Inertia Radical RadicalReturn Interior Quadratic Schur Factors Normalize '
    'Cubic Positive Series SeriesResidual SeriesNode TraceColumn TraceMatrix TraceGram Trace Closure').split()]
GROUPS = ('exclusion radical_return interior duplicate factor positive series_node trace_return '
          'geometry closure model').split()
MAP = ROOT/'scope'/'packet.tsv'


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected packet module')
    seen=set(modules()+anchor.NEW+prior.NEW)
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
                loc[ident]=('packet/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+[NEW[-1]]


def make_driver(base,leaves):
    return prior.make_driver(base,leaves).replace('"row-', '"packet-')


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
        (base.BUILD/'packet-roots').write_text('\n'.join(roots))
        (base.BUILD/'packet-groups').write_text('\n'.join(
            label+' '+replay.NS+'packet_'+label for label in GROUPS))
        (base.BUILD/'PacketCheck.lean').write_text(driver)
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
        base.ROOT=anchor.HERE
        base.CHAPTERS.extend(anchor.NEW)
        for m in anchor.NEW:
            base.build(m,cache,fd,False)
        base.ROOT=prior.HERE
        base.CHAPTERS.extend(prior.NEW)
        for m in prior.NEW:
            base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','PacketCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'packet-audit.json').read_bytes()
    finally:
        os.close(fd)


REQUIRES = {
 'exclusion':'w xx pos yx yy nonneg','orthogonal':'w xx pos yx yy',
 'nondegenerate':'w xx pos inside member radical','index':'w inside xx pos',
 'interior':'h','duplicate':'h',
 'transpose':'w sum entry','lift':'w sum rc','span':'sum lift','read':'w sum lift rb out',
 'zero':'w sum h az','perp':'w ra','kernel':'w sum ry rc lift','radical':'w sum ry rc lift left',
 'zero_lift':'w sum ry rc lift zero','dependence':'w sum ry rc lift',
 'boundary_unique':'w one two','boundary':'w witness','radical_return':'h',
 'single':'w sum coeff one p q','unit':'w pin sum','add':'w pin sum p q add',
 'map':'sum pos move','weight':'w sum pos g','distribute':'w pin sum one axis p q add',
 'features':'w pin axis','factor':'w pin sum axis one af pos',
 'inverse':'w pin one pos','amplitude':'w pin sum one pos ps','amp_single':'w one x y',
 'cube_unique':'w one p q','powers':'w pin sum one axis grow','evaluate':'w sum one p axis',
 'compact':'w pin sum axis','positive':'h',
 'triangle_unique':'w s t','frame_product':'w pin seg nk pow','weighted_product':'w seg pow',
 'triple_product':'w pin seg nk tri pow','triangle_step':'w hn nk kr ht hv','series_zero':'w rd',
 'frame_step':'w nk prev next dx','triple_step':'w nk prev next dx','residual':'w rd',
 'series_at':'w pin hn nk seg tri ht triangle kk dd','exponents':'w pin seg',
 'series_laws':'w pin','series_node':'h',
 'trace_rotate':'w sum','trace_add':"w left right ax by' cz dt",'trace_dot':'w h',
 'trace_cycle':'w ab ic rb rc','trace_column':'w xy uv xz iv ut jy ry rv rz rt ac rs',
 'trace_matrix':'w xy zt vu xz iv ut jy ry rt','trace_gram':'w pin tri',
 'trace_unit':'w pin tri aa bb cc','trace_signed':'w pin tri pa pb pc',
 'trace_unique':'w pin hf hg hh one two','trace_laws':'w pin','trace_return':'h','trace_model':'',
 'geometry':'w pin k l','closure':'','model':''}
USES = {
 'exclusion':'hs_norm hs_add ball_lift_live ro_product ro_proper',
 'radical_return':'packet_lift packet_dependence packet_radical packet_kernel packet_read packet_boundary',
 'interior':'packet_exclusion packet_index packet_orthogonal packet_nondegenerate',
 'duplicate':'index_next packet_zero_lift packet_nondegenerate hs_partner hs_compact',
 'factor':'packet_features hp_expansion packet_weight packet_add packet_distribute aq_quad',
 'positive':'packet_evaluate packet_single packet_powers packet_unit packet_factor packet_amplitude '
            'packet_inverse hs_compact packet_compact',
 'series_node':'packet_exponents packet_frame_product packet_triple_product packet_residual packet_series_at',
 'trace_return':'packet_trace_unique packet_trace_matrix packet_trace_column packet_trace_gram packet_trace_signed',
 'geometry':'packet_trace_laws packet_series_laws packet_compact packet_dependence hs_compact hs_partner',
 'closure':'packet_geometry hs_member_rule hs_exact_criterion',
 'model':'packet_closure hs_member_read hs_direct_datum'}
DEFS = ['Packet'+s for s in ('Convolution Cubic Frame Geometry Left Lift Outer Positive Product Quadratic '
    'Radical Readouts Residual SeriesAt SeriesLaws Span Sum TraceLaws TraceTriangle Traces Triangle Triple Vector').split()]
DIRECT = ['radical_return','interior','duplicate','positive','series_node','trace_return']
MATCHES = ['packet_geometry.match_1','packet_geometry.match_2','packet_trace_laws.match_1']


def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('packet/')}
    wanted={ns+'packet_'+name for name in REQUIRES}
    expected=wanted|{ns+k for k in DEFS}
    require(changed==expected and not changed & old.keys(),'module scope')
    helpers={ns+k for k in MATCHES}
    require(len(rows)==len(data) and data.keys()==old.keys()|expected|helpers,'missing or extra declarations')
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
    for n in sorted(changed|helpers):
        if n in helpers:
            owner=n.rsplit('.',1)[0]
            require({r[0] for r in rows if n in r[3]}=={owner},'wrong match owner '+n)
            m,line,_=loc[owner]
            kind='definition'
        else:
            m,line,kind=loc[n]
        _,k,sig,deps,types=data[n]
        require(k==kind and set(types)<=set(deps)<=data.keys(),'bad declaration '+n)
        conditions=[]
        if n in wanted:
            key=n[len(ns+'packet_'):]
            proof_args=[(v,h) for v,p,h,_ in binders[n][1] if p]
            require([v for v,h in proof_args]==REQUIRES[key].split(),'wrong assumptions '+n+repr(proof_args))
            if key in DIRECT:
                require(proof_args==[('h','Concise.ContactInput.datum')],'changed datum')
            conditions=[v+'='+h for v,h in proof_args]
        else:
            require(kind=='definition' and not binders.keys() & dependency_set(n),
                    'definition depends on recovery')
        listing.append([n[len(ns):],k,m+'.lean',line,c.show(conditions),c.show(d[len(ns):] for d in deps if d in changed|helpers)])
    require([label for label,*_ in groups]==GROUPS,'missing profile')
    for label,total,num,extra in groups:
        seen=dependency_set(ns+'packet_'+label)
        require(len(seen)==total and len(binders.keys()&seen)==num and 0<=extra<=generated,
                'wrong dependency count '+label)
        short={n.split('.')[-1] for n in seen}
        require(set(USES[label].split())<=short,'missing dependency '+label+
                ' '+repr(set(USES[label].split())-short))
        if label!='model':
            require(not {'hs_direct_datum','hs_response_exists','shear_exists','Fld'} & short,
                    'model dependence '+label)
        if label in ('exclusion','factor'):
            require(not short&{'packet_geometry','packet_closure','packet_model','shear_selection'},
                    'circular packet dependency')
        if label in ('series_node','trace_return','radical_return','interior','positive','duplicate'):
            require({'hs_exact_criterion','hs_member_rule'}<=short,'missing datum supplier or readback')
    return data,binders,table(listing)

# A comparison measures internal coverage only. In particular a corrected
# inference never promotes the original manuscript statement to proved.
ITEMS = {
    '191':('definition','exponents,series_laws'),
    '192':('internal','exponents,series_laws,frame_product,residual'),
    '193':('definition','series_at,series_laws'),
    '194':('partial','series_at,series_laws,series_node'),
    '195':('definition','series_node,residual'),
    '196':('internal','frame_product,triple_product,residual,series_node'),
    '197':('internal','exponents,series_at,series_node'),
    '201':('internal','positive,compact,powers,amplitude,factor,single,weight'),
    '236':('internal','trace_matrix,trace_gram,trace_unique,trace_return'),
    '262':('internal','exclusion,index,interior'),
    '263':('partial','orthogonal,interior,boundary_unique'),
    '264':('definition','radical,perp'),
    '265':('internal','read,kernel,radical,radical_return'),
    '266':('correction','duplicate,dependence,nondegenerate,radical'),
    '560':('repetition','series_laws,exponents'),
    '577':('repetition','trace_gram,trace_return'),
    '588':('repetition','kernel,radical'),
    '646':('correction','duplicate,dependence,boundary'),
}


def compare_claims(ns,binders):
    old,stats=prior.compare_claims(ns,binders)
    require(old==(prior.OUT/'claims.tsv').read_bytes(),'earlier comparison changed')
    with MAP.open() as f:
        links=list(csv.DictReader(f,delimiter='\t'))
    mapping={r['key']:r for r in links}
    require(len(links)==len(mapping) and mapping.keys()==ITEMS.keys(),'changed packet scope')
    for key,row in mapping.items():
        kind,keys=ITEMS[key]
        names=['packet_'+k for k in keys.split(',')]
        require(row['comparison']==kind and row['theorems'].split(',')==names and
                row['boundary'] and row['internal_result'],'incomplete packet comparison '+key)
        for n in names:
            require(ns+n in binders,'missing mapped theorem '+n)
    src=list(csv.DictReader(io.StringIO(old.decode()),delimiter='\t'))
    rows=[list(src[0])[:-2]+['packet','internal_comparison','exact_source_status']]
    new={}
    for entry in src:
        k=entry['key']
        kind='-'
        if k in mapping:
            kind=mapping[k]['comparison']
            require(entry['id'].startswith('CDI:'),'wrong manuscript item')
            if entry['category']=='assertion' and entry['internal_comparison']=='unmapped':
                new[k]=kind
            entry['internal_comparison']='mapped'
        rows.append(list(entry.values())[:-2]+[kind,entry['internal_comparison'],entry['exact_source_status']])
    require(set(new)=={'192','196','197','201','236','262','263','265','266'} and
            new['266']=='correction' and new['263']=='partial','wrong historical status')
    count=Counter(r['internal_comparison'] for r in src if r['category']=='assertion')
    require(count=={'mapped':stats['mapped']+len(new),'unmapped':stats['unmapped']-len(new)},
            'wrong coverage')
    return table(rows),dict(count,named_assertions=stats['named_assertions'],new_items=new)


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='3149e2f5a45cefb9d6c3b2f8f31f1a3991ce5c8ab69cee6987eaf77e033aaffa',
            'unexpected row checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('packet/')}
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
    applied=dict(book[2])
    for key in DIRECT:
        n=replay.NS+'packet_'+key
        require(n in applied and len(applied[n][0])==len(binders[n][1]),'partial result '+n)
    out['inventory.tsv']=listing
    out['claims.tsv'],scope=compare_claims(replay.NS,binders)
    sources=[HERE/(m+'.lean') for m in NEW]+[MAP,Path(__file__).resolve()]
    totals=dict(row_sha256=digest(stored),kernel_sha256=digest(raw),
        files={str(p.relative_to(ROOT)):digest(p.read_bytes()) for p in sources},
        modules=NEW,extra_definitions=len(DEFS),generated_match_helpers=len(MATCHES),extra_theorems=len(REQUIRES),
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
        require((OUT/name).read_bytes()==value,'stale packet '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified finite packet proofs with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

"""Check the projection equality, the two outputs and the intrinsic sum."""
from pathlib import Path
import argparse
import csv
import io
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
import check_gauge as gauge
import check_recovery as recovery
import check_incidence as incidence
import check_inward as inward
import check_shared as shared
import check_basis as basis
import check_normalize as normalize
import check_echo as echo
import check_diagonal as diagonal
import check_corner as corner
import check_silence as silence
import check_exact as exact
import check_probe as probe
import check_live as live
import check_sample as sample
import check_report as report_stage
import check_reach as reach_stage
import check_single as single_stage
import check_pivot as pivot_stage
import check_weave as weave_stage
import check_reread as reread_stage
import check_finish as finish_stage
import check_table as table_stage
import check_frames as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

OUT = ROOT/'verification'/'transport'
LAYERS = {'transport':['RHTransit'+k for k in 'Link Compare Rectangle Slide Value Criterion Motion Closure'.split()]}
SOURCE = {m:d for d,ms in LAYERS.items() for m in ms}
NEW = list(SOURCE)


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    for folder,mods in LAYERS.items():
        require(set(mods)=={p.stem for p in (ROOT/folder).glob('*.lean')},'module set '+folder)
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+shared.NEW+basis.NEW+normalize.NEW+echo.NEW+diagonal.NEW+corner.NEW+silence.NEW+exact.NEW+probe.NEW+live.NEW+sample.NEW+report_stage.NEW+reach_stage.NEW+single_stage.NEW+pivot_stage.NEW+weave_stage.NEW+reread_stage.NEW+finish_stage.NEW+table_stage.NEW+prior.NEW)
    for name in NEW:
        src=(ROOT/SOURCE[name]/(name+'.lean')).read_text()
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
                loc[ident]=(SOURCE[name]+'/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+['RHTransitClosure']


def make_driver(base,leaves):
    return prior.make_driver(base,leaves).replace('"frames-', '"transit-')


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
        (base.BUILD/'transit-roots').write_text('\n'.join(roots))
        (base.BUILD/'transit-groups').write_text('\n'.join(
            label+' '+replay.NS+label for label in GROUPS))
        (base.BUILD/'TransitCheck.lean').write_text(driver)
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
        for layer in (anchor,row,packet,polar,gauge,recovery,incidence,inward,shared,basis,normalize,echo,diagonal,corner,silence,exact,probe,live,sample,report_stage,reach_stage,single_stage,pivot_stage,weave_stage,reread_stage,finish_stage,table_stage):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        for folder,ms in prior.LAYERS.items():
            base.ROOT=ROOT/folder
            base.CHAPTERS.extend(ms)
            for m in ms:
                base.build(m,cache,fd,False)
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.ROOT=ROOT/SOURCE[m]
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','TransitCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'transit-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = ['ProjectionLink']
# Anonymous arguments after the first colon are implications too.
REQUIRES = {
    'transit_rev':'h',
    'transit_join':'h g',
    'transit_edge':'fi off ke xy ea eb xa yb',
    'transit_contact':'unit ea eb ec h',
    'transit_pull':'sym pair ux vy xy',
    'transit_meet':'sym ee whole tag fi off de ke tp xy dt dp',
    'transit_answer':'sym ee whole tag unit fi off de ke sq xy ds link',
    'transit_bit':'back unit a a a a a a a a a a a a a',
    'transit_all':'back unit a a a a a a a a a a a a a',
    'transit_rectangle':'back unit a a a a a a a a a a a',
    'transit_supply':'h',
    'transit_inputs':'h',
    'transit_keep':'sym sep axis m ke xy ea eb xa yb',
    'transit_three':'sym ee whole zero rot fe de df axis m ou xy',
    'transit_follow':'sym sep axis same m xy link',
    'transit_value':'sol',
    'transit_criterion':'',
    'transit_equiv':'',
    'transit_marked':'',
    'transit_datum':'',
    'transit_add':'h',
    'transit_agreement':'sym eq xu yv',
    'transit_motion':'h',
    'transit_fold':'s',
    'transit_select':'h',
    'transit_exists':'',
}
GROUPS = list(REQUIRES)
USES = {
    'transit_rev':'ProjectionLink',
    'transit_join':'ProjectionLink',
    'transit_edge':'ProjectionLink Agree',
    'transit_contact':'transit_rev transit_join',
    'transit_pull':'Paired Agree',
    'transit_meet':'transit_join transit_edge raw_of_match',
    'transit_answer':'transit_contact transit_edge',
    'transit_bit':'transit_answer transit_meet table_recover finish_tag',
    'transit_all':'transit_pull transit_bit raw_second',
    'transit_rectangle':'transit_all',
    'transit_supply':'transit_rectangle',
    'transit_inputs':'transit_supply table_inputs',
    'transit_keep':'table_agree Slide',
    'transit_three':'transit_edge local_balance table_agree',
    'transit_follow':'transit_keep',
    'transit_value':'transit_three transit_follow axis_sum_iff table_move',
    'transit_criterion':'transit_inputs transit_value',
    'transit_equiv':'transit_criterion table_criterion',
    'transit_marked':'transit_equiv table_marked',
    'transit_datum':'transit_marked hs_exact_criterion',
    'transit_add':'transit_criterion transit_value an_group',
    'transit_agreement':'lift_step local_deterministic',
    'transit_motion':'transit_inputs shared_motion transit_agreement contact_translate transit_add',
    'transit_fold':'transit_motion hs_member_rule hs_both_inputs',
    'transit_select':'table_select transit_supply transit_fold',
    'transit_exists':'hs_direct_datum transit_datum transit_select',
}
MATCHES = {'transit_motion.match_1':['transit_motion'], 'transit_three.match_1':['transit_three']}


def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.split('/')[0] in LAYERS}
    wanted={ns+name for name in REQUIRES}
    require(changed==wanted|{ns+k for k in DEFS} and not changed & old.keys(),'module scope')
    helpers={ns+k for k in MATCHES}
    require(len(rows)==len(data) and data.keys()==old.keys()|changed|helpers,'missing or extra declaration')
    require(len(args)==len(binders) and binders.keys()==earlier.keys()|wanted,'wrong statements')
    for n,r in old.items():
        require(data[n]==r,'changed earlier declaration '+n)
    for n,a in earlier.items():
        require(binders[n]==a,'changed earlier argument '+n)
    listing=[['name','kind','module','line','proof_inputs','local_dependencies']]
    for n in sorted(changed|helpers):
        if n in helpers:
            owner=n.rsplit('.',1)[0]
            users={ns+k for k in MATCHES[n[len(ns):]]}
            require(owner in users and {r[0] for r in rows if n in r[3]}==users,'unexpected match users '+n)
            m,line,_=loc[owner]
            kind='definition'
        else:
            m,line,kind=loc[n]
        _,k,sig,deps,types=data[n]
        require(k==kind and set(types)<=set(deps)<=data.keys(),'bad declaration '+n)
        conditions=[]
        if n in wanted:
            key=n[len(ns):]
            proof_args=[(v,h) for v,p,h,_ in binders[n][1] if p]
            require([v for v,h in proof_args]==REQUIRES[key].split(),'wrong assumptions '+n+repr(proof_args))
            conditions=[v+'='+h for v,h in proof_args]
        else:
            require(kind=='definition','unexpected proposition '+n)
        listing.append([n[len(ns):],'generated match' if n in helpers else k,m+'.lean',line,
            c.show(conditions),c.show(d[len(ns):] for d in deps if d in changed|helpers)])
    require([label for label,*_ in groups]==GROUPS and set(GROUPS)==set(USES),'missing profile')
    for label,total,num,extra in groups:
        seen=set()
        todo=[ns+label]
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
        if label!='transit_exists':
            require(not {'hs_direct_datum','hs_response_exists','shear_exists','Fld','table_exists'} & short,
                    'model dependence '+label)
        if label in GROUPS[:GROUPS.index('transit_inputs')+1]:
            forbidden={'rax_solution','rw_marked','sgl_frame','hs_perp_motion','datum','DirectionTests',
                'hs_member','shared_motion','normalize_criterion','table_criterion','table_rectangle',
                'table_necessary','transit_value','transit_keep','transit_three','transit_follow'}
            require(not forbidden & short,'downstream dependency '+label+' '+repr(forbidden & short))
        if label in GROUPS[:GROUPS.index('transit_supply')+1]:
            forbidden={'PathTurn','LocalStep','Slide','Normalizes','IntrinsicSum','table_inputs','table_move'}
            require(not forbidden & short,'motion used '+label+' '+repr(forbidden & short))
        if label in GROUPS[:GROUPS.index('transit_rectangle')+1]:
            require(not {'table_supply','table_common','table_blank','table_diagonal','table_visible'} & short,
                    'common direction used in rectangle '+label)
    return data,binders,table(listing)


def criterion(ns,data,binders):
    """Count expanded definitions of actual hypotheses. RawRead includes relation quantifiers."""
    cells=['Contact.Row','Contact.A','Contact.Motion','Contact.Paired','Contact.Match',
           'Concise.NativeIncidencePlane.Origin','RawRead']
    core=cells+['Contact.Agree','ProjectionLink']
    marked=core+['SharedContact','ContactPath','PathMatch','PathSum','PathOpposite','PathLevel']
    goals=[(n,'h',core) for n in ('supply','inputs','add','motion')]
    goals+=[('select','h',marked)]
    out=[['theorem','hypothesis','definition','use','direct_definition_dependencies']]
    logic={'And','Or','Not','Iff','False','Exists'}
    for label,var,names in goals:
        key=ns+'transit_'+label
        refs=[ds for v,p,_,ds in binders[key][1] if p and v==var]
        require(len(refs)==1,'missing comparison hypothesis '+label)
        direct=set(refs[0])
        must={'Contact.A','Contact.Match',ns+'RawRead'}
        must.add('Contact.Paired')
        if 'Contact.Agree' in names:
            must.update({'Contact.Agree',ns+'ProjectionLink'})
        require(must<=direct,'missing direct test '+label)
        stop=logic|{'Eq'}
        used=set()
        todo=list(direct)
        while todo:
            k=todo.pop()
            if k in stop or k in used:
                continue
            require(data[k][1]=='definition','nondefinition in input '+label+' '+k)
            used.add(k)
            todo.extend(data[k][3])
        expected={n if '.' in n else ns+n:n for n in names}
        require(used==expected.keys(),'changed comparison definitions '+label+' '+repr(used^expected.keys()))
        for k,n in expected.items():
            out.append(['transit_'+label,var,n,'direct' if k in direct else 'expanded',
                        c.show(sorted(expected[d] for d in data[k][3] if d in used))])
    return table(out)


def historical(ns,binders):
    """No change to the last comparison with the manuscript."""
    require(all(ns+name in binders for name in REQUIRES),'missing projection theorem')
    old=(prior.OUT/'claims.tsv').read_bytes()
    data=list(csv.reader(io.StringIO(old.decode()),delimiter='\t'))
    count=Counter(row[-2] for row in data[1:] if row[2]=='assertion')
    require(count=={'mapped':185,'unmapped':13},'scope changed')
    return old,dict(count,named_assertions=sum(count.values()),new_items={})


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='c1ff5962d1e0c6feaccb7b6259ccdeec73aa88556a5c5b6ad3c91be7942fb1d5',
            'unexpected frames checkpoint')
    before={n:item for n,item in locations.items() if item[0].split('/')[0] not in LAYERS}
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
    require(all(second.get(n)==entry for n,entry in basebook[7][0]),'lost an earlier application')
    out['direct.tsv']=anchor.applied_inputs(book,binders,data,calls,replay.NS)
    out['inventory.tsv']=listing
    out['criterion.tsv']=criterion(replay.NS,data,binders)
    out['claims.tsv'],scope=historical(replay.NS,binders)
    sources=[ROOT/SOURCE[m]/(m+'.lean') for m in NEW]+[ROOT/'audit'/'PointSyntax.lean.inc',Path(__file__).resolve()]
    totals=dict(frames_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale transport '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed transport kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified projection and motion with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

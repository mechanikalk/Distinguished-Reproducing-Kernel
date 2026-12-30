"""Check unit-row return, both motions and selection of the cubic graphs."""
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
import check_frames as frames_stage
import check_transport as transport_stage
import check_recenter as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

OUT = ROOT/'verification'/'unitrow'
LAYERS = {'unitrow':['RHUnitRow'+k for k in 'Cover Symmetry Reading Diagonal Total Supply Reverse Criterion Cubic Closure'.split()]}
SOURCE = {m:d for d,ms in LAYERS.items() for m in ms}
NEW = list(SOURCE)


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    for folder,mods in LAYERS.items():
        require(set(mods)=={p.stem for p in (ROOT/folder).glob('*.lean')},'module set '+folder)
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+shared.NEW+basis.NEW+normalize.NEW+echo.NEW+diagonal.NEW+corner.NEW+silence.NEW+exact.NEW+probe.NEW+live.NEW+sample.NEW+report_stage.NEW+reach_stage.NEW+single_stage.NEW+pivot_stage.NEW+weave_stage.NEW+reread_stage.NEW+finish_stage.NEW+table_stage.NEW+frames_stage.NEW+transport_stage.NEW+prior.NEW)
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
    return loc,leaves+['RHUnitRowClosure']


def make_driver(base,leaves):
    return prior.make_driver(base,leaves).replace('"recenter-', '"unitrow-')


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
        (base.BUILD/'unitrow-roots').write_text('\n'.join(roots))
        (base.BUILD/'unitrow-groups').write_text('\n'.join(
            label+' '+replay.NS+label for label in GROUPS))
        (base.BUILD/'UnitRowCheck.lean').write_text(driver)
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
        for folder,ms in {**frames_stage.LAYERS,**transport_stage.LAYERS,**prior.LAYERS}.items():
            base.ROOT=ROOT/folder
            base.CHAPTERS.extend(ms)
            for m in ms:
                base.build(m,cache,fd,False)
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.ROOT=ROOT/SOURCE[m]
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','UnitRowCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'unitrow-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = []
# Include anonymous implications in the proof arguments.
REQUIRES = {
    'unitrow_cover':'ret hit',
    'unitrow_zero':'ret ee fi off left right',
    'unitrow_detect':'back ee xt ex',
    'unitrow_image':'back ee p ei ix',
    'unitrow_reach':'back ee xt ex',
    'unitrow_symmetry':'h a',
    'unitrow_orbit':'h a a a',
    'unitrow_run':'h ee',
    'unitrow_read':'h ee',
    'unitrow_invariant':'h ee p ei xj',
    'unitrow_positive':'h ee ex xy',
    'unitrow_decide':'h ee',
    'unitrow_column':'h et kt',
    'unitrow_shared':'h ee kk et kt',
    'unitrow_pin':'h ee kk p ei kj ie',
    'unitrow_diagonal':'h ee kk',
    'unitrow_contact':'h ee xy',
    'unitrow_visible':'h kt',
    'unitrow_cases':'h hit',
    'unitrow_move':'h ee p xi iy',
    'unitrow_total':'h ee',
    'unitrow_cells':'h ee',
    'unitrow_point':'h ee',
    'unitrow_order':'h ee',
    'unitrow_first':'h ee a',
    'unitrow_supply':'h',
    'unitrow_reverse':'ret a',
    'unitrow_reverse_iff':'',
    'unitrow_joint':'',
    'unitrow_expand':'h',
    'unitrow_equiv':'',
    'unitrow_inputs':'h',
    'unitrow_motion':'h',
    'unitrow_unmarked':'',
    'unitrow_criterion':'',
    'unitrow_marked':'',
    'unitrow_datum':'',
    'unitrow_formula':'s ee',
    'unitrow_graphs':'s ee',
    'unitrow_readback':'s ee',
    'unitrow_fold':'s ee',
    'unitrow_select':'h',
    'unitrow_exists':'',
}
GROUPS = list(REQUIRES)
USES = {
    'unitrow_cover':'recenter_split recenter_cancel transit_edge recenter_local',
    'unitrow_zero':'recenter_split recenter_cancel transit_edge recenter_local',
    'unitrow_detect':'table_transfer raw_self',
    'unitrow_image':'Paired',
    'unitrow_reach':'unitrow_detect unitrow_image reread_names ge_touch',
    'unitrow_symmetry':'unitrow_cover unitrow_image unitrow_reach',
    'unitrow_orbit':'unitrow_cover unitrow_reach sc_join',
    'unitrow_run':'unitrow_symmetry raw_reproduce',
    'unitrow_read':'unitrow_run raw_axis_total raw_of_match',
    'unitrow_invariant':'unitrow_read raw_chain',
    'unitrow_positive':'unitrow_reach unitrow_invariant reread_rename',
    'unitrow_decide':'unitrow_read',
    'unitrow_column':'reread_agree unitrow_orbit raw_transpose',
    'unitrow_shared':'unitrow_positive unitrow_column',
    'unitrow_pin':'unitrow_decide unitrow_shared unitrow_positive',
    'unitrow_diagonal':'unitrow_pin',
    'unitrow_contact':'unitrow_cover unitrow_positive unitrow_diagonal',
    'unitrow_visible':'unitrow_cover unitrow_read reread_blank unitrow_orbit',
    'unitrow_cases':'unitrow_visible unitrow_zero',
    'unitrow_move':'unitrow_contact raw_second raw_transpose',
    'unitrow_total':'unitrow_cases unitrow_move unitrow_invariant table_transfer',
    'unitrow_cells':'unitrow_run unitrow_total raw_whole self_return_iff',
    'unitrow_point':'unitrow_total reread_recognize unitrow_reach',
    'unitrow_order':'unitrow_cells reread_order unitrow_invariant',
    'unitrow_first':'unitrow_cells unitrow_point reread_directions unitrow_orbit unitrow_order table_return',
    'unitrow_supply':'unitrow_first unitrow_cells raw_contact',
    'unitrow_reverse':'recenter_rev',
    'unitrow_reverse_iff':'unitrow_reverse',
    'unitrow_joint':'unitrow_reverse_iff unitrow_symmetry',
    'unitrow_expand':'unitrow_joint unitrow_supply',
    'unitrow_equiv':'unitrow_expand recenter_at table_cells',
    'unitrow_inputs':'recenter_inputs unitrow_expand recenter_at',
    'unitrow_motion':'recenter_motion unitrow_expand',
    'unitrow_unmarked':'recenter_unmarked unitrow_equiv',
    'unitrow_criterion':'recenter_criterion recenter_all unitrow_equiv unitrow_expand',
    'unitrow_marked':'unitrow_criterion recenter_marked',
    'unitrow_datum':'unitrow_marked hs_exact_criterion',
    'unitrow_formula':'unitrow_run recenter_sum cancel_equation hs_exact_equations',
    'unitrow_graphs':'unitrow_formula cancel_graph rax_same_mark hs_exact_equations hs_group_duality',
    'unitrow_readback':'hs_input_faces hs_face_order',
    'unitrow_fold':'unitrow_unmarked unitrow_readback hs_exact_repeat hs_member_rule',
    'unitrow_select':'unitrow_inputs normalize_criterion unitrow_graphs unitrow_fold recenter_sum hs_exact_equations',
    'unitrow_exists':'unitrow_select unitrow_unmarked hs_direct_datum hs_exact_criterion',
}
MATCHES = {
    'unitrow_cover.match_1':['unitrow_cover','unitrow_zero'],
    'unitrow_formula.match_1':['unitrow_formula'],
    'unitrow_pin.match_1':['unitrow_pin'],
    'unitrow_run.match_1':['unitrow_run'],
    'unitrow_total.match_1':['unitrow_total'],
}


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
        if label!='unitrow_exists':
            require(not {'hs_direct_datum','hs_response_exists','shear_exists','Fld','table_exists'} & short,
                    'model dependence '+label)
        if label in GROUPS[:GROUPS.index('unitrow_inputs')+1]:
            forbidden={'rax_solution','rw_marked','sgl_frame','hs_perp_motion','datum','DirectionTests',
                'hs_member','shared_motion','normalize_criterion','table_criterion','table_rectangle',
                'table_necessary','IntrinsicSum','transit_criterion','transit_value','transit_keep','transit_three','transit_follow'}
            require(not forbidden & short,'downstream dependency '+label+' '+repr(forbidden & short))
        if label in GROUPS[:GROUPS.index('unitrow_equiv')+1]:
            forbidden={'PathTurn','LocalStep','Slide','Normalizes','IntrinsicSum','table_inputs','table_move'}
            require(not forbidden & short,'motion used '+label+' '+repr(forbidden & short))
        if label in {'unitrow_cover','unitrow_zero','unitrow_reverse','unitrow_reverse_iff'}:
            require(not {'RawRead','Match','Paired','Motion'} & short,'paired tests in geometry '+label)
        if label=='unitrow_select':
            forbidden={'datum','DistinctAxis','hs_direct_datum','hs_exact_criterion','recenter_select',
                'unitrow_marked','PathLevel','PathOpposite','unitrow_datum','unitrow_exists'}
            require(not forbidden & short,'selection depends on naming or a solution model '+repr(forbidden & short))
    return data,binders,table(listing)


def criterion(ns,data,binders):
    """Count expanded definitions of actual hypotheses. RawRead includes relation quantifiers."""
    cells=['Contact.Row','Contact.A','Contact.Motion','Contact.Paired','Contact.Match',
           'Concise.NativeIncidencePlane.Origin','RawRead']
    core=cells+['Contact.Agree','PairLink']
    goals=[(n,'h',core) for n in ('diagonal','total','first','supply','expand','inputs','motion','select')]
    goals.extend((n,'ret',['Contact.Row','Contact.A','Contact.Agree',
                 'Concise.NativeIncidencePlane.Origin','PairLink']) for n in ('cover','zero','reverse'))
    out=[['theorem','hypothesis','definition','use','direct_definition_dependencies']]
    logic={'And','Or','Not','Iff','False','Exists'}
    for label,var,names in goals:
        key=ns+'unitrow_'+label
        refs=[ds for v,p,_,ds in binders[key][1] if p and v==var]
        require(len(refs)==1,'missing comparison hypothesis '+label)
        direct=set(refs[0])
        must={'Concise.NativeIncidencePlane.Origin',ns+'PairLink'}
        if var=='h':
            must.update({'Contact.A','Contact.Match','Contact.Paired',ns+'RawRead'})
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
            out.append(['unitrow_'+label,var,n,'direct' if k in direct else 'expanded',
                        c.show(sorted(expected[d] for d in data[k][3] if d in used))])
    return table(out)


def historical(ns,binders):
    """No change to the last comparison with the manuscript."""
    require(all(ns+name in binders for name in REQUIRES),'missing unit-row theorem')
    old=(prior.OUT/'claims.tsv').read_bytes()
    data=list(csv.reader(io.StringIO(old.decode()),delimiter='\t'))
    count=Counter(row[-2] for row in data[1:] if row[2]=='assertion')
    require(count=={'mapped':185,'unmapped':13},'scope changed')
    return old,dict(count,named_assertions=sum(count.values()),new_items={})


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='e0a4e5ede0b37c8c17a25932a29c49fad4bcd2774f7d9a69e7866691adfca661',
            'unexpected recenter checkpoint')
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
    totals=dict(recenter_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale unitrow '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed unitrow kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified unit-row return and cubic selection with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

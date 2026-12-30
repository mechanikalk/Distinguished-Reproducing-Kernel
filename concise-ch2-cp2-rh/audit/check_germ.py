"""Check joint return and the formal quadratic term of both selected faces."""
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
import check_recenter as recenter_stage
import check_unitrow as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

OUT = ROOT/'verification'/'germ'
LAYERS = {'germ':['RHGerm'+k for k in 'Endpoint Extract Reassemble Selection Polynomial Remainder Scale Expansion Diagonal Closure'.split()]}
SOURCE = {m:d for d,ms in LAYERS.items() for m in ms}
NEW = list(SOURCE)


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    for folder,mods in LAYERS.items():
        require(set(mods)=={p.stem for p in (ROOT/folder).glob('*.lean')},'module set '+folder)
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+shared.NEW+basis.NEW+normalize.NEW+echo.NEW+diagonal.NEW+corner.NEW+silence.NEW+exact.NEW+probe.NEW+live.NEW+sample.NEW+report_stage.NEW+reach_stage.NEW+single_stage.NEW+pivot_stage.NEW+weave_stage.NEW+reread_stage.NEW+finish_stage.NEW+table_stage.NEW+frames_stage.NEW+transport_stage.NEW+recenter_stage.NEW+prior.NEW)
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
    return loc,leaves+['RHGermClosure']


def make_driver(base,leaves):
    return prior.make_driver(base,leaves).replace('"unitrow-', '"germ-')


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
        (base.BUILD/'germ-roots').write_text('\n'.join(roots))
        (base.BUILD/'germ-groups').write_text('\n'.join(
            label+' '+replay.NS+label for label in GROUPS))
        (base.BUILD/'GermCheck.lean').write_text(driver)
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
        for folder,ms in {**frames_stage.LAYERS,**transport_stage.LAYERS,**recenter_stage.LAYERS,**prior.LAYERS}.items():
            base.ROOT=ROOT/folder
            base.CHAPTERS.extend(ms)
            for m in ms:
                base.build(m,cache,fd,False)
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.ROOT=ROOT/SOURCE[m]
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','GermCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'germ-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = []
# Include anonymous implications in the proof arguments.
REQUIRES = {
    'coupled_reference':"kz read",
    'coupled_witness':"h kt",
    'coupled_entry':"h link kt",
    'coupled_row':"h link",
    'coupled_symmetry':"h a",
    'coupled_reverse':"h",
    'coupled_named':"h kt ka",
    'coupled_extract':"h",
    'coupled_reassemble':"h",
    'coupled_equiv':"",
    'coupled_criterion':"",
    'coupled_inputs':"h",
    'coupled_fold':"s ee",
    'coupled_select':"h",
    'coupled_exists':"",
    'germ_polynomial':"w ii iq qt tm",
    'germ_remainder':"w qq pg ru ky yr gb rb a",
    'germ_scale':"w ss ic cd rv kz lz",
    'germ_radius':"w ab bc rv kh nh rx",
    'germ_expansion':"w ss iq qt tm",
    'germ_diagonal':"w k' l' a",
    'germ_closure':"h",
}
GROUPS = list(REQUIRES)
USES = {
    'coupled_reference':"raw_chain Row Paired",
    'coupled_witness':"raw_self sc_refl PairLink",
    'coupled_entry':"recenter_join recenter_rev",
    'coupled_row':"coupled_entry",
    'coupled_symmetry':"coupled_witness coupled_reference coupled_row",
    'coupled_reverse':"coupled_symmetry recenter_split unitrow_reverse_iff",
    'coupled_named':"table_transfer coupled_row coupled_reference",
    'coupled_extract':"coupled_reverse coupled_named table_transfer",
    'coupled_reassemble':"unitrow_expand unitrow_cases table_opposite reread_invariant recenter_cancel",
    'coupled_equiv':"coupled_extract coupled_reassemble",
    'coupled_criterion':"coupled_equiv unitrow_unmarked",
    'coupled_inputs':"coupled_extract unitrow_inputs transit_inputs",
    'coupled_fold':"coupled_criterion hs_member_rule unitrow_readback",
    'coupled_select':"coupled_extract unitrow_select coupled_fold unitrow_formula",
    'coupled_exists':"unitrow_exists coupled_select",
    'germ_polynomial':"signed_product_cancel trace_sign_sum raq_medial",
    'germ_remainder':"polar_half aq_quad hs_sign_unique",
    'germ_scale':"raq_medial ag_distrib",
    'germ_radius':"raq_medial ag_distrib",
    'germ_expansion':"germ_polynomial germ_remainder germ_scale germ_radius",
    'germ_diagonal':"germ_expansion zonal_metric_iff zonal_response_iff hs_compact hs_partner",
    'germ_closure':"coupled_select germ_diagonal hs_member_rule",
}
MATCHES = {'coupled_reference.match_1':['coupled_reference']}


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
        if label!='coupled_exists':
            require(not {'hs_direct_datum','hs_response_exists','shear_exists','Fld','table_exists'} & short,
                    'model dependence '+label)
        if label in set(GROUPS[:GROUPS.index('coupled_extract')+1])|{'coupled_inputs'}:
            forbidden={'rax_solution','rw_marked','sgl_frame','hs_perp_motion','datum','DirectionTests',
                'hs_member','shared_motion','normalize_criterion','table_criterion','table_rectangle',
                'table_necessary','IntrinsicSum','coupled_reassemble','coupled_criterion','unitrow_unmarked'}
            require(not forbidden & short,'downstream dependency '+label+' '+repr(forbidden & short))
        if label in GROUPS[:GROUPS.index('coupled_extract')+1]:
            forbidden={'PathTurn','LocalStep','Slide','Normalizes','IntrinsicSum','table_inputs','table_move'}
            require(not forbidden & short,'motion used '+label+' '+repr(forbidden & short))
        if label in {'coupled_select','germ_closure'}:
            forbidden={'datum','DistinctAxis','hs_direct_datum','hs_exact_criterion','recenter_select',
                'unitrow_marked','PathLevel','PathOpposite','unitrow_datum','unitrow_exists'}
            require(not forbidden & short,'unexpected selection dependency '+repr(forbidden & short))
    return data,binders,table(listing)


def criterion(ns,data,binders):
    """Count expanded definitions of actual hypotheses. RawRead includes relation quantifiers."""
    cells=['Contact.Row','Contact.A','Contact.Motion','Contact.Paired','Contact.Match',
           'Concise.NativeIncidencePlane.Origin','RawRead']
    core=cells+['Contact.Agree','PairLink']
    goals=[(n,'h',core) for n in ('coupled_witness','coupled_entry','coupled_row',
        'coupled_symmetry','coupled_reverse','coupled_named','coupled_extract',
        'coupled_inputs','coupled_select','germ_closure')]
    out=[['theorem','hypothesis','definition','use','direct_definition_dependencies']]
    logic={'And','Or','Not','Iff','False','Exists'}
    for label,var,names in goals:
        key=ns+label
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
            out.append([label,var,n,'direct' if k in direct else 'expanded',
                        c.show(sorted(expected[d] for d in data[k][3] if d in used))])
    return table(out)


COMPARISONS={
    '289':('partial','coupled_select germ_polynomial germ_remainder germ_scale germ_radius germ_expansion germ_diagonal germ_closure',
           'At the selected diagonals with m=t^3, g=1-m and q=sign*s^2, every formal correction 2E=sign*g+g^2 W and R=(2s)^2+s^4 A admits 8E+s^4 V=3R.',
           'The comparison uses a squared coordinate R. Identifying the geodesic radius and logarithm and bounding the analytic remainders remain open.')
}


def historical(ns,binders):
    source=list(csv.reader(io.StringIO((prior.OUT/'claims.tsv').read_text()),delimiter='\t'))
    rows=[source[0][:-2]+['germ']+source[0][-2:]]
    links=[['key','comparison','theorems','internal_result','boundary']]
    updates={}
    for row in source[1:]:
        key=row[0]
        status=row[-2]
        tag='-'
        if key in COMPARISONS:
            require(status=='unmapped' and row[2]=='assertion' and key not in updates,'prior scope '+key)
            require(row[3]=='Second-order compact-dual matching','wrong source statement')
            tag,names,result,boundary=COMPARISONS[key]
            require(all(ns+n in binders and n in REQUIRES for n in names.split()),'missing supplier '+key)
            links.append([key,tag,','.join(names.split()),result,boundary])
            updates[key]=tag
            status='mapped'
        rows.append(row[:-2]+[tag,status,row[-1]])
    require(updates=={'289':'partial'},'scope statuses')
    prev=json.loads((prior.OUT/'totals.json').read_text())['scope']
    count=Counter(r[-2] for r in rows[1:] if r[2]=='assertion')
    require(count=={'mapped':prev['mapped']+1,'unmapped':prev['unmapped']-1},'scope delta')
    return table(rows),dict(count,named_assertions=prev['named_assertions'],new_items=updates,
                            definition_links=[]),table(links)


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='55b2af5a1145fdf807204ae0551218cafb462e61d007e060c2fc58e84fad9097',
            'unexpected unitrow checkpoint')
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
    out['claims.tsv'],scope,out['comparisons.tsv']=historical(replay.NS,binders)
    sources=[ROOT/SOURCE[m]/(m+'.lean') for m in NEW]+[ROOT/'audit'/'PointSyntax.lean.inc',Path(__file__).resolve()]
    totals=dict(unitrow_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale germ '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed germ kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified coupled return and formal quadratic term with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

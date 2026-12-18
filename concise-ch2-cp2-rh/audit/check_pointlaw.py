"""Audit the point equation, projection stability, detection, separation and both cubic graphs."""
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
import check_unitrow as unitrow_stage
import check_germ as germ_stage
import check_contactlaw as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

OUT = ROOT/'verification'/'pointlaw'
LAYERS = {'pointlaw':['RHPointLaw'+k for k in 'Tests Return Paths Read Detection Forward Three Bound Converse Separation Boundary Motion Selection Closure'.split()]}
SOURCE = {m:d for d,ms in LAYERS.items() for m in ms}
NEW = list(SOURCE)


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    for folder,mods in LAYERS.items():
        require(set(mods)=={p.stem for p in (ROOT/folder).glob('*.lean')},'module set '+folder)
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+shared.NEW+basis.NEW+normalize.NEW+echo.NEW+diagonal.NEW+corner.NEW+silence.NEW+exact.NEW+probe.NEW+live.NEW+sample.NEW+report_stage.NEW+reach_stage.NEW+single_stage.NEW+pivot_stage.NEW+weave_stage.NEW+reread_stage.NEW+finish_stage.NEW+table_stage.NEW+frames_stage.NEW+transport_stage.NEW+recenter_stage.NEW+unitrow_stage.NEW+germ_stage.NEW+prior.NEW)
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
    return loc,leaves+['RHPointLawClosure']


def make_driver(base,leaves):
    return prior.make_driver(base,leaves).replace('"contactlaw-', '"pointlaw-')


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
        (base.BUILD/'pointlaw-roots').write_text('\n'.join(roots))
        (base.BUILD/'pointlaw-groups').write_text('\n'.join(
            label+' '+replay.NS+label for label in GROUPS))
        (base.BUILD/'PointLawCheck.lean').write_text(driver)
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
        for folder,ms in {**frames_stage.LAYERS,**transport_stage.LAYERS,**recenter_stage.LAYERS,**unitrow_stage.LAYERS,**germ_stage.LAYERS,**prior.LAYERS}.items():
            base.ROOT=ROOT/folder
            base.CHAPTERS.extend(ms)
            for m in ms:
                base.build(m,cache,fd,False)
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.ROOT=ROOT/SOURCE[m]
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','PointLawCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'pointlaw-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = ['JointProjection','ThreeProjections','ReturnMatch']
GROUPS = ["pointlaw_edge","pointlaw_link","pointlaw_stable","pointlaw_entry","pointlaw_row","pointlaw_symmetry","pointlaw_reverse","pointlaw_cover","pointlaw_paths","pointlaw_match","pointlaw_read","pointlaw_internal","pointlaw_detect","pointlaw_reach","pointlaw_extract","pointlaw_three","pointlaw_flip","pointlaw_axis","pointlaw_bounded","pointlaw_invariant","pointlaw_witness","pointlaw_recover","pointlaw_separate","pointlaw_point","pointlaw_four","pointlaw_equiv","pointlaw_criterion","pointlaw_inputs","pointlaw_motion","pointlaw_fold","pointlaw_select","pointlaw_exists","pointlaw_closure"]
MATCHES = {"pointlaw_three.match_1":["pointlaw_three"],"pointlaw_witness.match_1":["pointlaw_witness"]}
REQUIRES = {
    'pointlaw_edge':"h",
    'pointlaw_link':"h",
    'pointlaw_stable':"link stable",
    'pointlaw_entry':"h link kt",
    'pointlaw_row':"h link",
    'pointlaw_symmetry':"h a",
    'pointlaw_reverse':"h",
    'pointlaw_cover':"h",
    'pointlaw_paths':"sym cover pair",
    'pointlaw_match':"sym cover",
    'pointlaw_read':"h kt",
    'pointlaw_internal':"h xt kx",
    'pointlaw_detect':"h kt kx",
    'pointlaw_reach':"h kt kx",
    'pointlaw_extract':"h",
    'pointlaw_three':"sym ee whole zero rot fe de df axis m ou xy",
    'pointlaw_flip':"link",
    'pointlaw_axis':"sol blank ea add",
    'pointlaw_bounded':"s ee zero",
    'pointlaw_invariant':"s ee zero edge",
    'pointlaw_witness':"h cover kt hit same",
    'pointlaw_recover':"h",
    'pointlaw_separate':"h ee fi off same cross",
    'pointlaw_point':"h",
    'pointlaw_four':"",
    'pointlaw_equiv':"",
    'pointlaw_criterion':"",
    'pointlaw_inputs':"h",
    'pointlaw_motion':"h",
    'pointlaw_fold':"s ee",
    'pointlaw_select':"h",
    'pointlaw_exists':"",
    'pointlaw_closure':"h",
}
USES = {
    'pointlaw_edge':"transit_edge recenter_local",
    'pointlaw_link':"pointlaw_edge recenter_join",
    'pointlaw_stable':"PairLink ThreeProjections JointProjection",
    'pointlaw_entry':"pointlaw_stable",
    'pointlaw_row':"pointlaw_entry",
    'pointlaw_symmetry':"pointlaw_link pointlaw_row",
    'pointlaw_reverse':"pointlaw_symmetry unitrow_reverse_iff",
    'pointlaw_cover':"incidence_lift",
    'pointlaw_paths':"incidence_lift incidence_pair incidence_return",
    'pointlaw_match':"pointlaw_paths incidence_return",
    'pointlaw_read':"pointlaw_match pointlaw_cover contactlaw_image",
    'pointlaw_internal':"pointlaw_read",
    'pointlaw_detect':"pointlaw_internal contactlaw_agree",
    'pointlaw_reach':"pointlaw_detect ge_touch reread_names",
    'pointlaw_extract':"pointlaw_reach pointlaw_reverse",
    'pointlaw_three':"local_balance raw_projection table_agree",
    'pointlaw_flip':"PairLink",
    'pointlaw_axis':"pointlaw_three axis_sum_iff",
    'pointlaw_bounded':"recenter_axis recenter_sum pointlaw_axis pointlaw_flip",
    'pointlaw_invariant':"pointlaw_bounded pointlaw_edge",
    'pointlaw_witness':"contactlaw_internal contactlaw_fixed pointlaw_paths",
    'pointlaw_recover':"pointlaw_invariant pointlaw_witness incidence_identity",
    'pointlaw_separate':"pointlaw_row pointlaw_read pointlaw_edge",
    'pointlaw_point':"contactlaw_point pointlaw_extract",
    'pointlaw_four':"pointlaw_edge cancel_conflict pointlaw_row recovery_hermitian",
    'pointlaw_equiv':"pointlaw_extract pointlaw_recover",
    'pointlaw_criterion':"pointlaw_equiv contactlaw_criterion",
    'pointlaw_inputs':"pointlaw_extract contactlaw_inputs unitrow_inputs",
    'pointlaw_motion':"pointlaw_extract contactlaw_motion unitrow_motion",
    'pointlaw_fold':"pointlaw_criterion unitrow_readback hs_member_rule",
    'pointlaw_select':"pointlaw_fold pointlaw_extract contactlaw_select",
    'pointlaw_exists':"contactlaw_exists pointlaw_equiv pointlaw_select",
    'pointlaw_closure':"pointlaw_select incidence_equation incidence_repeat pointlaw_bounded incidence_sum",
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
        if label not in {'pointlaw_exists','pointlaw_four'}:
            require(not {'hs_direct_datum','hs_response_exists','shear_exists','Fld','table_exists'} & short,
                    'model dependence '+label)
        if label in set(GROUPS[:GROUPS.index('pointlaw_extract')+1])|{'pointlaw_inputs',
            'pointlaw_separate','pointlaw_point'}:
            forbidden={'rax_solution','rw_marked','sgl_frame','hs_perp_motion','datum','DirectionTests',
                'hs_member','shared_motion','normalize_criterion','table_criterion','table_rectangle',
                'table_necessary','IntrinsicSum','pointlaw_recover','pointlaw_criterion','unitrow_unmarked','contactlaw_recover',
                'contactlaw_criterion','pointlaw_invariant','pointlaw_bounded'}
            require(not forbidden & short,'downstream dependency '+label+' '+repr(forbidden & short))
        if label in GROUPS[:GROUPS.index('pointlaw_extract')+1]+['pointlaw_separate','pointlaw_point']:
            forbidden={'PathTurn','LocalStep','Slide','Normalizes','IntrinsicSum','table_inputs','table_move'}
            require(not forbidden & short,'motion used '+label+' '+repr(forbidden & short))
        if label in {'pointlaw_separate','pointlaw_reach','pointlaw_four'}:
            forbidden={'pointlaw_extract','contactlaw_extract','pointlaw_recover','unitrow_inputs',
                       'unitrow_motion','table_inputs','contactlaw_select','pointlaw_select'}
            require(not forbidden & short,'circular reference '+label)
        if label in {'pointlaw_select','pointlaw_closure'}:
            forbidden={'datum','DistinctAxis','hs_direct_datum','hs_exact_criterion','recenter_select',
                'unitrow_marked','PathLevel','PathOpposite','unitrow_datum','unitrow_exists'}
            require(not forbidden & short,'unexpected selection dependency '+repr(forbidden & short))
    return data,binders,table(listing)


def criterion(ns,data,binders):
    """Follow proof-input dependencies through every mathematical definition."""
    core=['Contact.Row','Contact.A','Contact.Agree','Concise.NativeIncidencePlane.Origin',
          'JointProjection','ThreeProjections','SharedContact','ContactPath','PathReturn','ReturnMatch']
    goals=[(n,'h',core) for n in ('pointlaw_entry','pointlaw_row','pointlaw_symmetry','pointlaw_reverse',
        'pointlaw_read','pointlaw_internal','pointlaw_detect','pointlaw_reach','pointlaw_extract',
        'pointlaw_separate','pointlaw_point','pointlaw_inputs','pointlaw_motion','pointlaw_select','pointlaw_closure')]
    out=[['theorem','hypothesis','definition','use','direct_definition_dependencies']]
    logic={'And','Or','Not','Iff','False','Exists'}
    for label,var,names in goals:
        key=ns+label
        refs=[ds for v,p,_,ds in binders[key][1] if p and v==var]
        require(len(refs)==1,'missing comparison hypothesis '+label)
        direct=set(refs[0])
        must={'Concise.NativeIncidencePlane.Origin','Contact.A',ns+'JointProjection',
              ns+'ThreeProjections',ns+'ContactPath',ns+'PathReturn',ns+'ReturnMatch'}
        require(must==direct-logic,'missing direct test '+label)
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


def historical(ns,binders):
    """Keep the manuscript comparisons unchanged in a foundations-only step."""
    previous=json.loads((prior.OUT/'totals.json').read_text())['scope']
    claims=(prior.OUT/'claims.tsv').read_bytes()
    rows=list(csv.reader(io.StringIO(claims.decode()),delimiter='\t'))
    count=Counter(r[-2] for r in rows[1:] if r[2]=='assertion')
    require(count=={k:previous[k] for k in ('mapped','unmapped')},'changed manuscript inventory')
    require(all(ns+n in binders for n in REQUIRES),'missing theorem')
    return claims,dict(count,named_assertions=previous['named_assertions'],new_items={},
                       definition_links=[]),table([['key','comparison','theorems','internal_result','boundary']])


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='dd3bd0f2e2fbfe669ca3b93548af7a7079d57ea9ac61486b54555fee1387aa46',
            'unexpected contactlaw checkpoint')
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
    totals=dict(contactlaw_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale pointlaw '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed pointlaw kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified point equation, separation and selection with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

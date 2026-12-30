"""Audit contact return with one probe, one aligned reading and either face."""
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
import check_contactlaw as contact_stage
import check_pointlaw as point_stage
import check_spectral as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

OUT = ROOT/'verification'/'axisread'
LAYERS = {'axisread':['RHAxisRead'+k for k in 'Reverse Read Opposite Back Route Point Witness Motion Selection Faces One Restore Record Contacts Closure Boundary'.split()]}
SOURCE = {m:d for d,ms in LAYERS.items() for m in ms}
NEW = list(SOURCE)


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    for folder,mods in LAYERS.items():
        require(set(mods)=={p.stem for p in (ROOT/folder).glob('*.lean')},'module set '+folder)
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+shared.NEW+basis.NEW+normalize.NEW+echo.NEW+diagonal.NEW+corner.NEW+silence.NEW+exact.NEW+probe.NEW+live.NEW+sample.NEW+report_stage.NEW+reach_stage.NEW+single_stage.NEW+pivot_stage.NEW+weave_stage.NEW+reread_stage.NEW+finish_stage.NEW+table_stage.NEW+frames_stage.NEW+transport_stage.NEW+recenter_stage.NEW+unitrow_stage.NEW+germ_stage.NEW+contact_stage.NEW+point_stage.NEW+prior.NEW)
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
    return loc,leaves+['RHAxisReadBoundary']


def make_driver(base,leaves):
    return prior.make_driver(base,leaves).replace('"spectral-', '"axisread-')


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
        (base.BUILD/'axisread-roots').write_text('\n'.join(roots))
        (base.BUILD/'axisread-groups').write_text('\n'.join(
            label+' '+replay.NS+label for label in GROUPS))
        (base.BUILD/'AxisReadCheck.lean').write_text(driver)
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
        for folder,ms in {**frames_stage.LAYERS,**transport_stage.LAYERS,**recenter_stage.LAYERS,**unitrow_stage.LAYERS,**germ_stage.LAYERS,**contact_stage.LAYERS,**point_stage.LAYERS,**prior.LAYERS}.items():
            base.ROOT=ROOT/folder
            base.CHAPTERS.extend(ms)
            for m in ms:
                base.build(m,cache,fd,False)
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.ROOT=ROOT/SOURCE[m]
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','AxisReadCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'axisread-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = []
GROUPS = ["axisread_row","axisread_reverse","axisread_probe","axisread_own","axisread_cycle","axisread_preserve","axisread_image","axisread_opposite","axisread_replace","axisread_extract","axisread_necessary","axisread_back","axisread_iff","axisread_common","axisread_unbound","axisread_rename","axisread_cover","axisread_match","axisread_local","axisread_points","axisread_partner","axisread_witness","axisread_finite","axisread_finite_iff","axisread_inputs","axisread_point_inputs","axisread_motion","axisread_criterion","axisread_previous","axisread_fold","axisread_select","axisread_normalize","axisread_change","axisread_compare","axisread_level","axisread_one","axisread_restore","axisread_record","axisread_contacts","axisread_empty","axisread_nonempty","axisread_closure","axisread_exists","axisread_minimum","axisread_direction","axisread_four"]
MATCHES = {"axisread_empty.match_1":["axisread_empty"],"axisread_empty.match_2":["axisread_empty"],"axisread_four.match_1":["axisread_four"],"axisread_nonempty.match_1":["axisread_nonempty"],"axisread_opposite.match_1":["axisread_opposite"],"axisread_record.match_1":["axisread_record"],"axisread_restore.match_1":["axisread_restore"],"axisread_restore.match_2":["axisread_restore"]}
REQUIRES = {
    'axisread_row':"h link",
    'axisread_reverse':"h",
    'axisread_probe':"h kk",
    'axisread_own':"h a a",
    'axisread_cycle':"h a",
    'axisread_preserve':"cyc kk p ki xj",
    'axisread_image':"sym kk read",
    'axisread_opposite':"sym cyc kk hit",
    'axisread_replace':"sym own cyc kk",
    'axisread_extract':"h",
    'axisread_necessary':"h",
    'axisread_back':"h",
    'axisread_iff':"",
    'axisread_common':"h link",
    'axisread_unbound':"h",
    'axisread_rename':"kz cover",
    'axisread_cover':"h kk",
    'axisread_match':"cover m",
    'axisread_local':"sym zz cover test",
    'axisread_points':"h",
    'axisread_partner':"w zz bc zb cc",
    'axisread_witness':"w h zz",
    'axisread_finite':"h",
    'axisread_finite_iff':"",
    'axisread_inputs':"h",
    'axisread_point_inputs':"h",
    'axisread_motion':"h",
    'axisread_criterion':"",
    'axisread_previous':"",
    'axisread_fold':"s ee",
    'axisread_select':"h",
    'axisread_normalize':"s",
    'axisread_change':"s side",
    'axisread_compare':"s ee side ii",
    'axisread_level':"s",
    'axisread_one':"",
    'axisread_restore':"s ee a",
    'axisread_record':"s ee",
    'axisread_contacts':"",
    'axisread_empty':"empty",
    'axisread_nonempty':"h",
    'axisread_closure':"h",
    'axisread_exists':"",
    'axisread_minimum':"",
    'axisread_direction':"h kt",
    'axisread_four':"",
}
USES = {
    'axisread_row':"recenter_join recenter_rev",
    'axisread_reverse':"axisread_row recenter_split unitrow_reverse_iff",
    'axisread_probe':"axisread_row",
    'axisread_own':"axisread_probe contactlaw_image",
    'axisread_cycle':"axisread_probe axisread_reverse contactlaw_first",
    'axisread_preserve':"raw_chain raw_flip sc_refl",
    'axisread_image':"ge_touch reread_names",
    'axisread_opposite':"axisread_preserve reread_null",
    'axisread_replace':"axisread_image axisread_opposite contactlaw_transport",
    'axisread_extract':"axisread_replace axisread_cycle axisread_own axisread_reverse",
    'axisread_necessary':"unitrow_read table_transfer",
    'axisread_back':"axisread_necessary recenter_split",
    'axisread_iff':"axisread_back axisread_extract",
    'axisread_common':"pointlaw_stable",
    'axisread_unbound':"axisread_common pointlaw_link",
    'axisread_rename':"SharedContact",
    'axisread_cover':"axisread_unbound axisread_rename pointlaw_cover",
    'axisread_match':"incidence_lift",
    'axisread_local':"axisread_match incidence_return incidence_lift",
    'axisread_points':"axisread_unbound axisread_cover axisread_local",
    'axisread_partner':"incidence_image ge_touch reread_names",
    'axisread_witness':"axisread_partner incidence_compare incidence_pair",
    'axisread_finite':"axisread_witness pointlaw_invariant pointlaw_bounded",
    'axisread_finite_iff':"axisread_points axisread_finite",
    'axisread_inputs':"unitrow_inputs axisread_extract",
    'axisread_point_inputs':"axisread_inputs axisread_points",
    'axisread_motion':"unitrow_motion axisread_extract",
    'axisread_criterion':"unitrow_unmarked axisread_iff",
    'axisread_previous':"pointlaw_criterion axisread_criterion",
    'axisread_fold':"axisread_criterion hs_member_rule hs_exact_repeat",
    'axisread_select':"axisread_extract unitrow_select axisread_fold",
    'axisread_normalize':"incidence_level hs_flip_fixed",
    'axisread_change':"act_same_links hs_input_faces",
    'axisread_compare':"axisread_change axisread_normalize act_loop incidence_equation",
    'axisread_level':"bare_level hs_flip_fixed",
    'axisread_one':"axisread_level hs_face_runs axisread_extract hs_face_of",
    'axisread_restore':"axisread_level unitrow_readback hs_rebase_solution hs_common_unit",
    'axisread_record':"axisread_restore axisread_change axisread_compare axisread_finite axisread_motion hs_member_rule",
    'axisread_contacts':"axisread_criterion unitrow_readback incidence_equation",
    'axisread_empty':"axisread_contacts",
    'axisread_nonempty':"axisread_inputs",
    'axisread_closure':"axisread_previous spectral_closure axisread_contacts axisread_record hs_member_read",
    'axisread_exists':"axisread_closure pointlaw_exists",
    'axisread_minimum':"axisread_reverse recenter_split",
    'axisread_direction':"JointProjection",
    'axisread_four':"pointlaw_four axisread_row",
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
        if label not in {'axisread_exists','axisread_four'}:
            banned={'hs_direct_datum','hs_response_exists','shear_exists','Fld','table_exists','pointlaw_exists',
                    'DistinctAxis','datum','hs_exact_criterion','Classical','propext','choice','sorryAx','sound'}
            require(not banned & short,'external or marked dependency '+label+' '+repr(banned & short))
        early=GROUPS[:GROUPS.index('axisread_partner')]+['axisread_inputs','axisread_point_inputs',
            'axisread_minimum','axisread_direction','axisread_nonempty']
        if label in early:
            downstream={'rax_solution','rw_marked','sgl_frame','hs_perp_motion','datum','hs_member',
                'normalize_criterion','table_criterion','table_necessary','IntrinsicSum','axisread_finite',
                'pointlaw_recover','pointlaw_criterion','unitrow_unmarked','contactlaw_recover',
                'contactlaw_criterion','pointlaw_invariant','pointlaw_bounded','spectral_closure'}
            require(not downstream & short,'downstream dependency '+label+' '+repr(downstream & short))
        if label in early and label not in {'axisread_inputs','axisread_point_inputs','axisread_nonempty'}:
            banned={'PathTurn','LocalStep','Slide','Normalizes','table_inputs','table_move'}
            require(not banned & short,'premature motion '+label+' '+repr(banned & short))
        if label in {'axisread_inputs','axisread_point_inputs','axisread_select'}:
            banned={'axisread_back','axisread_finite','axisread_iff','axisread_necessary','axisread_criterion',
                    'axisread_previous','axisread_record','axisread_contacts','axisread_closure'}
            if label=='axisread_select': # only the fold uses the converse
                banned-={'axisread_back','axisread_iff','axisread_necessary','axisread_criterion'}
            require(not banned & short,'reverse implication used '+label+' '+repr(banned & short))
        if label in {'axisread_minimum','axisread_direction','axisread_four'}:
            require(not {'axisread_extract','axisread_inputs','axisread_motion','axisread_points'} & short,
                    'endpoint test used in boundary argument')
    return data,binders,table(listing)


SHORT=('axisread_own','axisread_cycle','axisread_extract','axisread_finite','axisread_inputs',
       'axisread_motion','axisread_select','axisread_nonempty','axisread_closure')
POINTS=('axisread_cover','axisread_points','axisread_point_inputs')


def criterion(ns,data,binders):
    """Trace both versions of the evaluation through all their definitions."""
    comparison=['Contact.Row','Contact.A','Contact.Agree','Concise.NativeIncidencePlane.Origin']
    short=comparison+['PairLink','Contact.Motion','Contact.Paired','Contact.Match']
    points=comparison+['JointProjection','ThreeProjections','SharedContact','ContactPath','PathReturn','PathMatch']
    goals=[(n,'h',short) for n in SHORT]+[(n,'h',points) for n in POINTS]
    out=[['theorem','hypothesis','definition','use','direct_definition_dependencies']]
    logic={'And','Or','Not','Iff','False','Exists'}
    for label,var,names in goals:
        key=ns+label
        refs=[ds for v,p,_,ds in binders[key][1] if p and v==var]
        require(len(refs)==1,'missing comparison hypothesis '+label)
        direct=set(refs[0])
        must={'Concise.NativeIncidencePlane.Origin','Contact.A'}
        if label in SHORT:
            must.update({ns+'PairLink','Contact.Paired','Contact.Match'})
        else:
            must.update({ns+'JointProjection',ns+'ThreeProjections',ns+'ContactPath',
                         ns+'PathReturn',ns+'PathMatch'})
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
    require(digest(stored)=='e2ec95ee09312d13b7f36e3edb46168281ca712575903ffe257c4bd1765fdc82',
            'unexpected spectral checkpoint')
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
    totals=dict(spectral_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale axisread '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed axisread kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified both single-probe equations and recovery from either graph with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

"""Replay the nonconstant diagonal criterion, selection and the radial product."""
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
import check_probe as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'live'
OUT = ROOT/'verification'/'live'
NEW = ['RHLive'+k for k in (
    'Pin Opposite Silent Cancel Direction Inputs Criterion Closure DepthRange DepthContrast DepthLaws Measurements Graph Order Clique').split()]


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected live module')
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+shared.NEW+basis.NEW+normalize.NEW+echo.NEW+diagonal.NEW+corner.NEW+silence.NEW+exact.NEW+prior.NEW)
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
                loc[ident]=('live/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+['RHLiveMeasurements','RHLiveClique']


def make_driver(base,leaves):
    driver=prior.make_driver(base,leaves).replace('"probe-', '"live-')
    start='namespace ProbeSyntax'
    end='end ProbeSyntax'
    require(driver.count(start)==driver.count(end)==driver.count('ProbeSyntax.check checked')==1,
            'changed prior syntax check')
    scan=driver[driver.index(start):driver.index(end)+len(end)]
    extra=scan.replace('ProbeSyntax','LiveSyntax').replace('`probe_', '`live_')
    extra=extra.replace('`live_agreement,`live_measurements]', '`live_recover,`live_measurements,`live_depth]')
    extra=extra.replace('the local comparison inputs','the nonconstant diagonal inputs')
    require(extra.count('`live_depth')==2,'missing input scan')
    return driver.replace(scan,scan+'\n'+extra).replace('ProbeSyntax.check checked',
        'ProbeSyntax.check checked\n  LiveSyntax.check checked')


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
        (base.BUILD/'live-roots').write_text('\n'.join(roots))
        (base.BUILD/'live-groups').write_text('\n'.join(
            label+' '+replay.NS+'live_'+label for label in GROUPS))
        (base.BUILD/'LiveCheck.lean').write_text(driver)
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
        for layer in (anchor,row,packet,polar,gauge,recovery,incidence,inward,shared,basis,normalize,echo,diagonal,corner,silence,exact,prior):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','LiveCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'live-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = []
POINT = prior.POINT
COMMON='r zero ee probe change law'
STAGE=COMMON+' eq quiet de df'
REQUIRES = {
    'unique':'sym p zero ee fe law au av','pin':'sym p ee change xe keep',
    'detect':COMMON+' de df miss kt quiet silent','opposite':STAGE,
    'zero':STAGE+' ke h','test':COMMON+' eq a a a a','joint':'sym p ee eq probe fs orth',
    'cancel':STAGE+' ke ha hb','normal':STAGE+' both ke xe ye kx ky',
    'common':'sym p ee fs perp kt ix fi ki kj','direction':STAGE+' both kt ki kj',
    'contacts':STAGE+' both off','start':'ee miss cells eq','supply':'h','inputs':'h',
    'needed':'s','criterion':'','equiv':'','marked':'','datum':'','recover':'h',
    'fold':'s','select':'h','exists':'','measurements':'h',
    'depth_origin':'w','depth_scale':'w pin bx','depth_data':'w pin bx xc',
    'depth_product':"w pin bx by' xc yd",'depth_value':"w pin k' l' bx xc",
    'depth_contrast':"w pin k' l' bx by' bz xc yd zk cd",'depth_identity':'w pin bx xc',
    'depth_assoc':'w pin pc ab bc ic aj','depth_laws':"w pin k' l'",'depth':'h',
    'graph_axis':'casesQ meet kk kx','graph_read':'sym casesQ meet kk same',
    'graph_path':'casesQ meet path','graph_change':'casesQ meet kk kv',
    'graph_cells':'sym casesQ meet zero dec a','graph_value':'sym casesQ meet ee clique miss de df ke eb ft tb',
    'graph_order':'sym casesQ meet ee clique a a a a a a',
    'graph_search':'sym casesQ meet ee gap','six':''
}
USES = {
    'unique':'echo_quiet echo_separate','pin':'probe_stable corner_loops echo_pin echo_move',
    'detect':'live_pin live_unique silence_column exact_unit','opposite':'live_detect live_unique corner_one',
    'zero':'live_opposite live_unique echo_cross echo_project probe_stable','test':'live_zero exact_axis',
    'joint':'echo_quiet echo_line','cancel':'live_zero live_opposite corner_pair corner_one',
    'normal':'live_cancel echo_separate echo_self','common':'echo_line echo_quiet',
    'direction':'live_common live_normal silence_cover silence_perp','contacts':'live_direction',
    'start':'exact_cells probe_blank corner_search','supply':'live_start live_test probe_line live_joint silence_separate live_contacts',
    'inputs':'live_supply silence_supply corner_inputs','needed':'probe_needed exact_supply',
    'criterion':'live_inputs live_needed normalize_criterion','equiv':'live_criterion normalize_criterion',
    'marked':'live_equiv normalize_mark','datum':'live_marked hs_exact_criterion',
    'recover':'live_inputs live_supply exact_needed probe_local','fold':'live_needed exact_upgrade hs_member_rule echo_orbit',
    'select':'live_inputs live_fold normalize_select','exists':'live_datum live_select hs_direct_datum',
    'measurements':'live_select live_marked probe_metric_pairs hs_member_rule',
    'depth_origin':'polar_contrast_origin','depth_scale':'live_depth_origin polar_contrast_scale',
    'depth_data':'live_depth_scale','depth_product':'live_depth_data ball_minimum ball_range',
    'depth_value':'live_depth_data polar_contrast_at','depth_contrast':'live_depth_value hs_cube_product cube_same',
    'depth_identity':'live_depth_data rr_square_split','depth_assoc':'am_assoc',
    'depth_laws':'live_depth_identity live_depth_assoc live_depth_product live_depth_contrast',
    'depth':'live_select live_depth_laws hs_member_rule',
    'graph_axis':'Row Origin','graph_read':'live_graph_axis','graph_path':'live_graph_axis',
    'graph_change':'live_graph_path','graph_cells':'live_graph_change live_graph_read',
    'graph_value':'live_graph_axis live_graph_read','graph_order':'live_graph_value corner_name',
    'graph_search':'live_graph_read','six':'live_graph_search live_graph_order live_graph_cells live_needed probe_criterion'
}
GROUPS = list(REQUIRES)
MATCHES = {'live_'+n+'.match_1':['live_'+n] for n in 'opposite test'.split()}


def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('live/')}
    wanted={ns+'live_'+name for name in REQUIRES}
    require(changed==wanted|{ns+k for k in DEFS} and not changed & old.keys(),'module scope')
    helpers={ns+k for k in MATCHES}
    require(len(rows)==len(data) and data.keys()==old.keys()|changed|helpers,'missing or extra declaration')
    require(len(args)==len(binders) and binders.keys()==earlier.keys()|wanted,'wrong statements')
    for n,r in old.items():
        require(data[n]==r,'changed earlier declaration '+n)
    for n,a in earlier.items():
        require(binders[n]==a,'changed earlier argument '+n)
    plain={ns+k for k in POINT} | {'Contact.A','Contact.Agree','Contact.Row'}
    logical={'And','Or','Not','Exists','Iff','False','Eq'}
    for n in sorted(plain):
        require(data[n][1]=='definition' and set(data[n][3])<=plain|logical,
                'nonlocal symbol in point formula '+n+' '+repr(set(data[n][3])-plain-logical))
    require(set(data[ns+'CrossReading'][3])=={'And','Exists','Contact.A','Contact.Agree'},
            'cross reading uses a non-geometric predicate')
    require(set(data[ns+'ExactChange'][3])=={'And','Exists','Contact.A',ns+'ContactPath',ns+'PathMatch'},
            'unexpected change formula')
    require(set(data[ns+'ReturnedCell'][3])=={'And','Or','Not','Exists','Iff','Contact.A','Contact.Agree',
        ns+'ContactPath',ns+'ExactChange'},'unexpected cell formula')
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
            key=n[len(ns+'live_'):]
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
        todo=[ns+'live_'+label]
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
        if label!='exists':
            require(not {'hs_direct_datum','hs_response_exists','shear_exists','Fld'} & short,
                    'model dependence '+label)
        require(not {'exact_four','exact_full','silence_example','corner_example','normalize_four'} & short,
                    'boundary example used in proof '+label)
        if label in GROUPS[:GROUPS.index('inputs')+1]:
            forbidden={'rax_solution','rw_marked','sgl_frame','hs_perp_motion','datum','DirectionTests',
                'hs_member','shared_motion','normalize_criterion','live_needed','echo_queries','early_order',
                'silence_needed','live_uniform','silence_fold','exact_equalize','live_criterion',
                'exact_criterion','exact_inputs','exact_uniform','exact_two','exact_geometry','exact_assoc',
                'probe_local','probe_agreement','probe_needed','probe_supply','probe_criterion','probe_inputs',
                'probe_geometry','probe_join','probe_polar','probe_uniform','probe_select','live_six'}
            require(not forbidden & short,'downstream dependency '+label+' '+repr(forbidden & short))
        if label in GROUPS[:GROUPS.index('inputs')]:
            restricted={'LocalStep','LocalAnchor','echo_step','echo_agree','Slide','AxisSum','PathTurn',
                        'diag_one','diag_order','diag_tests','diag_turn','diag_inputs','corner_inputs',
                        'corner_cases','diag_total','diag_slide','silence_inputs','silence_second'}
            require(not restricted & short,'motion or frame used '+label+' '+repr(restricted & short))
        if label=='start':
            require(not {'CrossReading','diag_products','live_supply','live_unit','live_assoc'} & short,
                    'reading law used before geometry '+label)
        if label in ('supply','inputs'):
            require(not {'exact_reading','diag_order','exact_transfer','exact_fold','silence_classify'} & short,
                    'converse used in forward proof')
    return data,binders,table(listing)


def criterion(ns,data,binders):
    """Count definitions used by the *hypothesis* independently of its proof and conclusion."""
    base=['Contact.Row','Contact.A','Contact.Agree','SharedContact','ContactPath','PathMatch',
          'ExactChange','ReturnedCell']
    goals=[('supply','h',base+['CrossReading']),
           ('inputs','h',base+['CrossReading']),('recover','h',base+['CrossReading']),
           ('depth','h',base+['CrossReading','PathSum','PathOpposite','PathLevel']),
           ('measurements','h',base+['CrossReading','PathSum','PathOpposite','PathLevel']),
           ('select','h',base+['CrossReading','PathSum','PathOpposite','PathLevel'])]
    out=[['theorem','hypothesis','definition','use','direct_definition_dependencies']]
    logic={'And','Or','Not','Iff','False','Exists'}
    for label,var,names in goals:
        key=ns+'live_'+label
        refs=[ds for v,p,_,ds in binders[key][1] if p and v==var]
        require(len(refs)==1,'missing comparison hypothesis '+label)
        direct=set(refs[0])
        stop=logic|({'Eq'} if label in ('select','measurements','depth') else set())
        used=set()
        todo=list(direct)
        while todo:
            k=todo.pop()
            if k in stop or k in used:
                continue
            require(data[k][1]=='definition','nondefinition in input '+label+' '+k)
            used.add(k)
            todo.extend(data[k][3])
        expected={n if n.startswith('Contact.') else ns+n:n for n in names}
        require(used==expected.keys(),'changed point definitions '+label+' '+repr(used^expected.keys()))
        for k,n in expected.items():
            out.append(['live_'+label,var,n,'direct' if k in direct else 'expanded',
                        c.show(sorted(expected[d] for d in data[k][3] if d in used))])
    return table(out)


def radial_comparison(ns,binders):
    """The radial coordinate laws do not identify any external analytic functions."""
    source=list(csv.reader(io.StringIO((prior.OUT/'claims.tsv').read_text()),delimiter='\t'))
    rows=[source[0][:-2]+['live']+source[0][-2:]]
    entries={'293':('additivity-of-radial-contrast','depth_value depth_contrast',
                     'Cubic reciprocals and partner amplitudes multiply',
                     'No real logarithm or real distance identification'),
             '294':('associativity-and-identity','depth_origin depth_scale depth_product depth_identity depth_assoc',
                     'Attained positive coordinates are closed under associative product with identity one',
                     'No external arcosh formula or preferred radial direction')}
    links=[['key','comparison','theorems','internal_result','boundary']]
    hits={}
    for row in source[1:]:
        grade='-'
        if row[0] in entries:
            key=row[0]
            label,proofs,result,boundary=entries[key]
            require(row[1].startswith('CDI:stable-node-operations:') and row[1].endswith(':'+label) and
                    row[2]=='assertion' and row[-2:]==['unmapped','not-assessed'],'wrong historical claim')
            names=['live_'+k for k in proofs.split()+['depth_laws','depth']]
            require(all(ns+n in binders for n in names),'missing radial theorem')
            links.append([key,'partial',','.join(names),result,boundary])
            grade=hits[key]='partial'
            row[-2]='mapped'
        rows.append(row[:-2]+[grade]+row[-2:])
    prev=json.loads((prior.OUT/'totals.json').read_text())['scope']
    count=Counter(r[-2] for r in rows[1:] if r[2]=='assertion')
    require(hits.keys()==entries.keys() and count=={'mapped':prev['mapped']+2,'unmapped':prev['unmapped']-2},
            'wrong comparison count')
    scope=dict(count,named_assertions=prev['named_assertions'],new_items=hits,definition_links=[])
    return table(rows),scope,table(links)


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='cc2ee71122847791205d87da4c9f62af08ed68ee9da9619a05e807fdb3f9a065',
            'unexpected probe checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('live/')}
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
    out['claims.tsv'],scope,out['radial.tsv']=radial_comparison(replay.NS,binders)
    sources=[HERE/(m+'.lean') for m in NEW]+[ROOT/'audit'/'PointSyntax.lean.inc',Path(__file__).resolve()]
    totals=dict(probe_sha256=digest(stored),kernel_sha256=digest(raw),
        files={str(p.relative_to(ROOT)):digest(p.read_bytes()) for p in sources},
        modules=NEW,extra_definitions=len(DEFS),generated_match_helpers=len(MATCHES),extra_theorems=len(REQUIRES),
        point_formulas=POINT+['Contact.A','Contact.Agree','Contact.Row'],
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
        require((OUT/name).read_bytes()==value,'stale live '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed live kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified the live proofs with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

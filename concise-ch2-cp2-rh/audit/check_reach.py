"""Audit recovery of path coverage from conditional comparisons and the resulting pair."""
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
import check_report as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'reach'
OUT = ROOT/'verification'/'reach'
NEW = ['RHReach'+k for k in (
    'Transport Reading Pin Unit Silence Bridge Inputs Criterion Closure Band Gram Joint').split()]


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected reach module')
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+shared.NEW+basis.NEW+normalize.NEW+echo.NEW+diagonal.NEW+corner.NEW+silence.NEW+exact.NEW+probe.NEW+live.NEW+sample.NEW+prior.NEW)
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
                loc[ident]=('reach/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+['RHReachJoint']


def make_driver(base,leaves):
    driver=prior.make_driver(base,leaves).replace('"report-', '"reach-')
    start='namespace ReportSyntax'
    end='end ReportSyntax'
    require(driver.count(start)==driver.count(end)==driver.count('ReportSyntax.check checked')==1,
            'changed prior syntax check')
    scan=driver[driver.index(start):driver.index(end)+len(end)]
    extra=scan.replace('ReportSyntax','ReachSyntax').replace('`report_', '`reach_')
    extra=extra.replace('`ContactPath, `KeepsShared,','`ContactPath,')
    extra=extra.replace('[`EchoContact,','[`KeepsShared, `EchoContact,')
    extra=extra.replace('Checked the nonconstant diagonal inputs and rejected LocalStep, LocalAnchor and PathTurn as input atoms',
                        'Checked all reach inputs without KeepsShared, LocalStep, LocalAnchor or PathTurn')
    require(extra.count('`reach_joint')==2 and '[`KeepsShared, `EchoContact,' in extra and
            extra.count('`KeepsShared')==1,'missing input scan')
    return driver.replace(scan,scan+'\n'+extra).replace('ReportSyntax.check checked',
        'ReportSyntax.check checked\n  ReachSyntax.check checked')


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
        (base.BUILD/'reach-roots').write_text('\n'.join(roots))
        (base.BUILD/'reach-groups').write_text('\n'.join(
            label+' '+replay.NS+'reach_'+label for label in GROUPS))
        (base.BUILD/'ReachCheck.lean').write_text(driver)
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
        for layer in (anchor,row,packet,polar,gauge,recovery,incidence,inward,shared,basis,normalize,echo,diagonal,corner,silence,exact,probe,live,sample,prior):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','ReachCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'reach-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = []
POINT = [k for k in prior.POINT if k!='KeepsShared']
REQUIRES = {
    'up':'gap same xt ys', 'back':'sym gap same xt ys', 'tests':'sym gap same xt ys ts',
    'reverse':'sym gap same share ef', 'same':'sym gap xt ys xy','flat':'sym gap a a a','transfer':'sym gap a a a',
    'contact':'sym resolve','stable':'sym resolve nn','cases':'point resolve','read':'sym flat ks kt xt yt',
    'project':'sym flat reg resolve ki','self':'sym flat reg resolve target ks','quiet':'sym flat reg et fe ea fb',
    'off':'sym flat reg target et fe ea fb as\' bu','thin':'sym reg thin ab a a','rich':'sym reg target bad thin',
    'pin':'sym flat reg target bad resolve ee xe keep','unique':'sym flat reg target zero ee fe rule au av',
    'fix':'sym flat reg target bad resolve zero ee law quiet fs xe silent',
    'axis':'sym flat reg target bad resolve zero ee law quiet fs silent ea xa',
    'inverse':'sym flat reg target bad resolve zero ee law eq quiet de df',
    'double':'sym flat reg target bad resolve zero ee law eq quiet fs xt silent miss',
    'polar':'sym flat reg target bad resolve zero ee law eq quiet fs xt',
    'fork':'sym flat reg target bad resolve zero ee law eq ea ai xt','side':'fork fs away ai xt ea',
    'bridge':'sym flat reg target bad resolve zero ee law eq a a','extend':'sym reg ab bj ai xi',
    'total':'sym flat reg cases span ab ai bj','gap':'sym point resolve gap bad ee law eq a a a',
    'forget':'common a a a','supply':'h','recover':'h','inputs':'h','necessary':'s','criterion':'','equiv':'',
    'marked':'','datum':'','fold':'s','select':'h','exists':'','degree':"w pin k' l' a",'dual':'w','minors':'w a','joint':'h'
}
USES = {
    'up':'ContactPath SharedContact','back':'reach_up ge_touch','tests':'reach_back ge_touch',
    'reverse':'reach_tests','same':'reach_reverse','flat':'reach_same','transfer':'reach_same reach_up',
    'contact':'rw_column','stable':'reach_contact','cases':'report_silent','read':'rb_shift_meet',
    'project':'reach_read','self':'reach_project','quiet':'local_incidence','off':'reach_quiet',
    'thin':'ge_touch','rich':'reach_thin','pin':'reach_rich reach_stable','unique':'reach_quiet CrossReading',
    'fix':'reach_pin reach_project reach_unique corner_one','axis':'reach_fix','inverse':'reach_fix reach_self',
    'double':'reach_inverse reach_unique reach_off','polar':'reach_axis reach_double','fork':'reach_polar',
    'side':'A','bridge':'reach_fork reach_side reach_off','extend':'SharedContact',
    'total':'reach_extend ContactPath','gap':'reach_total reach_transfer reach_flat reach_cases reach_bridge report_null',
    'forget':'KeepsShared','supply':'reach_gap','recover':'reach_bridge reach_total reach_flat report_null',
    'inputs':'report_inputs reach_supply','necessary':'report_back reach_forget',
    'criterion':'reach_inputs reach_necessary normalize_criterion','equiv':'reach_criterion normalize_criterion',
    'marked':'reach_equiv normalize_mark','datum':'reach_marked hs_exact_criterion',
    'fold':'reach_necessary reach_supply exact_upgrade hs_member_rule',
    'select':'reach_inputs reach_fold normalize_select','exists':'reach_datum reach_select hs_direct_datum',
    'degree':'zonal_grid_response zresponse_degree ZResponse',
    'dual':'band_label_total band_flip band_dual raq_neg_add weight_negate weight_compensate',
    'minors':'gram_normalized_packet gram_characteristic diagonal_cubic hp_det_total hp_minor raq_neg_add',
    'joint':'reach_select reach_marked reach_degree reach_dual reach_minors hs_member_rule'
}
GROUPS = list(REQUIRES)
MATCHES = {'reach_'+n+'.match_1':['reach_'+n] for n in
           'double fix inverse pin project unique up'.split()}


def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('reach/')}
    wanted={ns+'reach_'+name for name in REQUIRES}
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
    require(set(data[ns+'KeepsShared'][3])=={'And','Exists','Contact.A',ns+'ContactPath'},
            'unexpected shared test formula')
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
            key=n[len(ns+'reach_'):]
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
        todo=[ns+'reach_'+label]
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
        require(not {'exact_four','exact_full','silence_example','corner_example','normalize_four','live_six'} & short,
                    'boundary example used in proof '+label)
        if label in GROUPS[:GROUPS.index('inputs')+1]:
            forbidden={'rax_solution','rw_marked','sgl_frame','hs_perp_motion','datum','DirectionTests',
                'hs_member','shared_motion','normalize_criterion','report_back','live_needed','echo_queries','early_order',
                'silence_needed','live_uniform','live_criterion','silence_fold','exact_equalize','report_criterion',
                'exact_criterion','exact_inputs','exact_uniform','exact_two','exact_geometry','exact_assoc',
                'probe_local','probe_agreement','probe_needed','probe_supply','probe_criterion','probe_inputs',
                'probe_geometry','probe_join','probe_polar','probe_uniform','probe_select','live_six'}
            require(not forbidden & short,'downstream dependency '+label+' '+repr(forbidden & short))
        if label in GROUPS[:GROUPS.index('inputs')]:
            restricted={'LocalStep','LocalAnchor','echo_step','echo_agree','Slide','AxisSum','PathTurn',
                        'diag_one','diag_order','diag_tests','diag_turn','diag_inputs','corner_inputs',
                        'corner_cases','diag_total','diag_slide','silence_inputs','silence_second'}
            require(not restricted & short,'motion or frame used '+label+' '+repr(restricted & short))
        if label in GROUPS[:GROUPS.index('inputs')]:
            forbidden={'sample_normal','Normalizes','sample_target','report_resolve','ReturnedCell',
                       'PathMatch','hs_pair_order','exact_upgrade','echo_contact','report_direction',
                       'report_iff','report_supply','sample_twice','normalize_second','Transmits',
                       'normalize_necessary','shared_send','SharedColumn','sample_inputs','reach_necessary'}
            require(not forbidden & short,'previous coverage used '+label+' '+repr(forbidden & short))
        if label in GROUPS[:GROUPS.index('gap')]+['recover']:
            require('KeepsShared' not in short,'coverage condition in path construction '+label)
        if label in GROUPS[:GROUPS.index('unique')]+['total','extend']:
            require('CrossReading' not in short,'composition law used before unit '+label)
        if label in ('gap','supply','inputs','recover'):
            require(not {'report_back','report_resolve','report_boundary','sample_back','sample_needed',
                         'sample_criterion','rax_solution','hs_member','reach_necessary','reach_forget',
                         'reach_criterion','reach_select'} & short,'converse used in forward proof')
    return data,binders,table(listing)


def criterion(ns,data,binders):
    """Count definitions used by the *hypothesis* independently of its proof and conclusion."""
    base=['Contact.Row','Contact.A','Contact.Agree','SharedContact','ContactPath']
    goals=[('supply','h',base+['CrossReading']),
           ('inputs','h',base+['CrossReading']),('recover','h',base+['CrossReading']),
           ('joint','h',base+['CrossReading','PathMatch','PathSum','PathOpposite','PathLevel']),
           ('select','h',base+['CrossReading','PathMatch','PathSum','PathOpposite','PathLevel'])]
    out=[['theorem','hypothesis','definition','use','direct_definition_dependencies']]
    logic={'And','Or','Not','Iff','False','Exists'}
    for label,var,names in goals:
        key=ns+'reach_'+label
        refs=[ds for v,p,_,ds in binders[key][1] if p and v==var]
        require(len(refs)==1,'missing comparison hypothesis '+label)
        direct=set(refs[0])
        require({'Contact.Row','Contact.A','Contact.Agree',ns+'ContactPath',
                 ns+'CrossReading'} <= direct,'missing direct point test '+label)
        stop=logic|({'Eq'} if label in ('select','joint') else set())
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
            out.append(['reach_'+label,var,n,'direct' if k in direct else 'expanded',
                        c.show(sorted(expected[d] for d in data[k][3] if d in used))])
    return table(out)


def historical(ns,binders):
    """Internal comparisons only. Keep exact historical status as a separate column."""
    source=list(csv.reader(io.StringIO((prior.OUT/'claims.tsv').read_text()),delimiter='\t'))
    rows=[source[0][:-2]+['reach']+source[0][-2:]]
    entries={
        '172':('k-types-and-representation-depth-nodes:proposition:admissibility-is-compact-dual','partial',
               'degree dual','The selected pair supplies the scalar response and tests compensated grid weights modulo six',
               'No characterization of general representations or exclusivity to the compact-dual pair'),
        '175':('scalar-compact-bands-and-casimir-labels:proposition:casimir-band-value','partial',
               'degree','Every scalar response of degree n has the unique label n(n+2)',
               'No general highest-weight Casimir formula or Lie group identification'),
        '189':('contragredient-node-duality:proposition:duality-preserves-admissibility','partial',
               'dual','Reflection of scalar grid cells reverses the weight and preserves compensated descent',
               'No general intertwining space or representation duality established'),
        '229':('finite-hermitian-kernel-operators:proposition:characteristic-coefficients','partial',
               'minors','Centered three-point characteristic with principal minors and actual determinant',
               'Restricted to normalized three-point packets')}
    links=[['key','comparison','theorems','internal_result','boundary']]
    hits={}
    for row in source[1:]:
        grade='-'
        if row[0] in entries:
            key=row[0]
            label,grade,proofs,result,boundary=entries[key]
            require(row[1]=='CDI:'+label and
                    row[2]=='assertion' and row[-2:]==['unmapped','not-assessed'],'wrong historical claim')
            names=['reach_'+k for k in proofs.split()+['joint']]
            require(all(ns+n in binders for n in names),'missing internal theorem')
            links.append([key,grade,','.join(names),result,boundary])
            hits[key]=grade
            row[-2]='mapped'
        rows.append(row[:-2]+[grade]+row[-2:])
    prev=json.loads((prior.OUT/'totals.json').read_text())['scope']
    count=Counter(r[-2] for r in rows[1:] if r[2]=='assertion')
    require(hits.keys()==entries.keys() and count=={'mapped':prev['mapped']+len(entries),'unmapped':prev['unmapped']-len(entries)},
            'wrong comparison count')
    scope=dict(count,named_assertions=prev['named_assertions'],new_items=hits,definition_links=[])
    return table(rows),scope,table(links)

def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='c874b6be2c9492d3def5225e6fe2a7a5992361068c6a4c15cceb73f38a559e81',
            'unexpected report checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('reach/')}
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
    sources=[HERE/(m+'.lean') for m in NEW]+[ROOT/'audit'/'PointSyntax.lean.inc',Path(__file__).resolve()]
    totals=dict(report_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale reach '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed reach kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified the coverage proofs with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

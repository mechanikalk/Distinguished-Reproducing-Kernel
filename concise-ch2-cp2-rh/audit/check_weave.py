"""Check path multiplication before the square condition and replay the selection equivalence."""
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
import check_pivot as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'weave'
OUT = ROOT/'verification'/'weave'
NEW = ['RHWeave'+k for k in (
    'Routes Axis Unit Rebase Pair Order Product Algebra Inputs Criterion Closure Joint').split()]


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected weave module')
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+shared.NEW+basis.NEW+normalize.NEW+echo.NEW+diagonal.NEW+corner.NEW+silence.NEW+exact.NEW+probe.NEW+live.NEW+sample.NEW+report_stage.NEW+reach_stage.NEW+single_stage.NEW+prior.NEW)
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
                loc[ident]=('weave/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+['RHWeaveJoint']


def make_driver(base,leaves):
    driver=prior.make_driver(base,leaves).replace('"pivot-', '"weave-')
    start='namespace PivotSyntax'
    end='end PivotSyntax'
    require(driver.count(start)==driver.count(end)==driver.count('PivotSyntax.check checked')==1,
            'changed prior syntax check')
    scan=driver[driver.index(start):driver.index(end)+len(end)]
    extra=scan.replace('PivotSyntax','WeaveSyntax').replace('`pivot_', '`weave_').replace(
        'Checked all pivot inputs','Checked all weave inputs')
    extra=extra.replace('`weave_two,`weave_three,',
        '`weave_prior,`weave_difference,`weave_multiply,`weave_roots,`weave_square,`weave_back,')
    for name in ('prior','difference','multiply','roots','square','back'):
        require(extra.count('`weave_'+name)==2,'missing point test '+name)
    require(extra.count('`weave_joint')==2 and extra.count('`KeepsShared')==1,'missing input scan')
    return driver.replace(scan,scan+'\n'+extra).replace('PivotSyntax.check checked',
        'PivotSyntax.check checked\n  WeaveSyntax.check checked')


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
        (base.BUILD/'weave-roots').write_text('\n'.join(roots))
        (base.BUILD/'weave-groups').write_text('\n'.join(
            label+' '+replay.NS+'weave_'+label for label in GROUPS))
        (base.BUILD/'WeaveCheck.lean').write_text(driver)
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
        for layer in (anchor,row,packet,polar,gauge,recovery,incidence,inward,shared,basis,normalize,echo,diagonal,corner,silence,exact,probe,live,sample,report_stage,reach_stage,single_stage,prior):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','WeaveCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'weave-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = []
POINT = prior.POINT
REQUIRES = {
    'reverse':'flat ei aj ea xt path',
    'edge':'sym flat reg eb bi h',
    'route':'sym flat reg eb bi xt path',
    'lift':'sym flat reg ei aj ea xt vs xv path',
    'id':'cover ei',
    'mark':'flat reg ei aj ea',
    'exchange':'check a a a a a a',
    'active':'xs path',
    'shorten':'flat reg cases ee check a a a a a a',
    'to_unit':'flat cover ee ex xt',
    'parameter':'sym flat reg cover ee check ea ai eb bj ex xt p q',
    'axis':'sym flat reg cover ee check a a a a a a',
    'old':'via a a a a a a',
    'loop':'flat reg ee via ea ai eb bj back xu bz',
    'live':'sym flat reg cover ee via ea ai xt xu xv',
    'unique':'sym flat reg cases cover ee via a a a a',
    'keep':'sym resolve carry cover ee unique a a',
    'rebase':'sym flat cover ee keep kt ai ka',
    'all':'sym resolve carry cover ee unique a a a a a',
    'insert':'sym cases cover ee keep check a a a a a a a',
    'pair':'sym ee p q ea back eb forth',
    'inverse':'sym flat reg cover ee check keep ea ai',
    'pairs':'sym flat reg cover ee check keep a a a',
    'commute':'sym total ee check',
    'prior':'h',
    'difference':'h',
    'recover':'h',
    'swap':'h',
    'transpose':'h',
    'rename':'xy h',
    'zero':'h z',
    'close':'h ex',
    'congr':'ee all ab xy h g',
    'partner':'ee pairs ea',
    'assoc':'ee id pairs h g f',
    'blank':'za zc',
    'mul_swap':'flat reg cases cover ee comm pairs eb h',
    'mul_back':'flat reg cases cover ee comm pairs ea ai',
    'multiply':'h',
    'roots':'h',
    'supply':'h',
    'back':'h',
    'inputs':'h',
    'necessary':'s',
    'criterion':'',
    'equiv':'',
    'marked':'',
    'datum':'',
    'square':'h',
    'fold':'s',
    'select':'h',
    'exists':'',
    'joint':'h'
}
GROUPS=list(REQUIRES)
USES = {
    'reverse':'single_path_dir normalize_flip',
    'edge':'SharedContact',
    'route':'single_live weave_edge single_path_dir',
    'lift':'single_live am_refl weave_reverse weave_route',
    'id':'am_refl incidence_lift repeat_paired sc_refl',
    'mark':'single_path_dir',
    'exchange':'am_refl',
    'active':'ContactPath',
    'shorten':'inward_blank weave_active weave_mark',
    'to_unit':'local_incidence single_live am_refl weave_reverse',
    'parameter':'single_live weave_to_unit weave_route ge_touch frame_direction am_refl weave_reverse incidence_unique repeat_paired sc_refl echo_name am_rev',
    'axis':'single_live weave_lift am_refl weave_parameter incidence_unique repeat_paired sc_refl echo_name am_rev',
    'old':'am_refl',
    'loop':'weave_mark',
    'live':'weave_to_unit single_live am_refl weave_route weave_loop ge_touch frame_direction weave_reverse incidence_unique repeat_paired sc_refl echo_name am_rev',
    'unique':'inward_blank weave_live',
    'keep':'single_shared pivot_flat pivot_transfer pivot_keep',
    'rebase':'single_live am_refl weave_reverse normalize_rebase weave_id',
    'all':'weave_rebase pivot_flat weave_keep',
    'insert':'inward_blank weave_active single_live normalize_rebase weave_id',
    'pair':'shared_send inward_both inward_chain inward_name am_rev shared_name frame_direction am_along rw_column',
    'inverse':'weave_to_unit weave_mark ge_touch frame_direction weave_pair inward_name am_rev',
    'pairs':'single_live weave_reverse weave_inverse am_refl incidence_pair weave_id',
    'commute':'weave_id repeat_paired incidence_lift sc_join am_refl ge_touch frame_direction incidence_unique echo_name am_rev',
    'prior':'pivot_recover pivot_flat pivot_transfer weave_shorten reach_cases weave_commute weave_axis',
    'difference':'pivot_recover pivot_flat pivot_transfer reach_cases weave_unique weave_insert weave_keep weave_shorten',
    'recover':'weave_old pivot_recover pivot_flat pivot_transfer weave_difference weave_shorten reach_cases weave_prior weave_all weave_pairs weave_keep',
    'swap':'local_incidence',
    'transpose':'weave_swap',
    'rename':'weave_transpose inward_name',
    'zero':'inward_blank',
    'close':'PathMul',
    'congr':'single_live am_refl weave_rename am_rev echo_name',
    'partner':'single_live am_refl',
    'assoc':'single_live inward_blank weave_zero weave_partner repeat_paired sc_join incidence_lift',
    'blank':'Origin ContactPath',
    'mul_swap':'weave_zero weave_mark weave_blank weave_partner repeat_paired inward_name am_rev',
    'mul_back':'weave_to_unit weave_mark weave_mul_swap weave_partner incidence_lift repeat_paired rb_shift_back weave_id',
    'multiply':'weave_recover pivot_recover weave_old pivot_flat pivot_transfer reach_cases weave_id weave_congr weave_close weave_mul_swap weave_assoc weave_mul_back weave_mark weave_blank',
    'roots':'weave_recover pivot_recover weave_old pivot_flat pivot_transfer reach_cases weave_id inward_name am_rev single_live weave_mark weave_transpose',
    'supply':'weave_recover weave_old single_live local_incidence',
    'back':'pivot_inputs pivot_recover weave_difference incidence_reach normalize_axis incidence_pair weave_id incidence_unique weave_mark pivot_flat pivot_transfer',
    'inputs':'pivot_inputs weave_supply',
    'necessary':'weave_back pivot_necessary',
    'criterion':'weave_necessary normalize_criterion weave_inputs',
    'equiv':'normalize_criterion weave_criterion',
    'marked':'normalize_mark and_congr weave_equiv',
    'datum':'hs_exact_criterion exists_congr weave_marked',
    'square':'weave_criterion weave_roots',
    'fold':'weave_necessary weave_supply hs_member_rule exact_upgrade',
    'select':'weave_inputs weave_fold normalize_select',
    'exists':'hs_direct_datum weave_datum weave_select',
    'joint':'weave_select single_rank hs_member_rule'
}
MATCHES = {'weave_blank.match_1':['weave_blank'],'weave_close.match_1':['weave_close']}

def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('weave/')}
    wanted={ns+'weave_'+name for name in REQUIRES}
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
            key=n[len(ns+'weave_'):]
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
        todo=[ns+'weave_'+label]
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
        if label in GROUPS[:GROUPS.index('back')]:
            restricted={'LocalStep','LocalAnchor','echo_step','echo_agree','Slide','AxisSum','PathTurn',
                        'diag_one','diag_order','diag_tests','diag_turn','diag_inputs','corner_inputs',
                        'corner_cases','diag_total','diag_slide','silence_inputs','silence_second'}
            require(not restricted & short,'motion or frame used '+label+' '+repr(restricted & short))
        if label in GROUPS[:GROUPS.index('back')]:
            forbidden={'sample_normal','Normalizes','sample_target','report_resolve','ReturnedCell',
                       'PathMatch','pivot_inputs','pivot_supply','pivot_necessary','weave_inputs','weave_back','exact_upgrade','echo_contact','report_direction',
                       'report_iff','report_supply','sample_twice','normalize_necessary','sample_inputs',
                       'reach_necessary','single_necessary','reach_gap','reach_inputs','single_gap',
                       'single_supply','single_inputs','reach_supply','reach_recover','report_inputs'}
            require(not forbidden & short,'previous criterion used '+label+' '+repr(forbidden & short))
        if label in GROUPS[:GROUPS.index('back')]:
            require(not {'pivot_unit','pivot_gap','pivot_three','pivot_spread','pivot_restrict',
                         'weave_necessary','weave_criterion'} & short,'unit step used '+label)
        if label in GROUPS[:GROUPS.index('roots')]:
            require(not {'weave_roots','weave_supply','weave_square'} & short,'square used '+label)
    return data,binders,table(listing)


def criterion(ns,data,binders):
    """Count definitions used by the *hypothesis* independently of its proof and conclusion."""
    base=['Contact.Row','Contact.A','Contact.Agree','SharedContact','ContactPath']
    goals=[('supply','h',base+['CrossReading']),
           ('inputs','h',base+['CrossReading']),('recover','h',base+['CrossReading']),
           ('prior','h',base+['CrossReading']),
           ('difference','h',base+['CrossReading']),
           ('multiply','h',base+['CrossReading']),
           ('roots','h',base+['CrossReading']),
           ('square','h',base+['CrossReading']),
           ('back','h',base+['CrossReading']),
           ('joint','h',base+['CrossReading','PathMatch','PathSum','PathOpposite','PathLevel']),
           ('select','h',base+['CrossReading','PathMatch','PathSum','PathOpposite','PathLevel'])]
    out=[['theorem','hypothesis','definition','use','direct_definition_dependencies']]
    logic={'And','Or','Not','Iff','False','Exists'}
    for label,var,names in goals:
        key=ns+'weave_'+label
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
            out.append(['weave_'+label,var,n,'direct' if k in direct else 'expanded',
                        c.show(sorted(expected[d] for d in data[k][3] if d in used))])
    return table(out)


def historical(ns,binders):
    """Internal comparisons only. Keep exact historical status as a separate column."""
    source=list(csv.reader(io.StringIO((prior.OUT/'claims.tsv').read_text()),delimiter='\t'))
    rows=[source[0][:-2]+['weave']+source[0][-2:]]
    require(all(ns+'weave_'+key in binders for key in ('inputs','criterion','fold','select','exists','joint')),
            'incomplete criterion proof')
    rows.extend(row[:-2]+['-']+row[-2:] for row in source[1:])
    prev=json.loads((prior.OUT/'totals.json').read_text())['scope']
    count=Counter(r[-2] for r in rows[1:] if r[2]=='assertion')
    require(all(count[k]==prev[k] for k in ('mapped','unmapped')), 'changed historical scope')
    scope=dict(count,named_assertions=prev['named_assertions'],new_items={},definition_links=[])
    links=[['key','comparison','theorems','internal_result','boundary']]
    return table(rows),scope,table(links)


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='60ff75c2ff24144cedf856e1f01b344257de51728004eef4c944513a9c84b4ad',
            'unexpected pivot checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('weave/')}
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
    totals=dict(pivot_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale weave '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed weave kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified multiplication and the square criterion with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

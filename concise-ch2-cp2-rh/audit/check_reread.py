"""Replay exact cell return, reciprocal perpendicularity and the selection equivalence."""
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
import check_weave as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'reread'
OUT = ROOT/'verification'/'reread'
NEW = ['RHReread'+k for k in (
    'Cell Square Orbit Reading Point Invariant Paths Transpose Inputs Criterion Closure Joint').split()]


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected reread module')
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+shared.NEW+basis.NEW+normalize.NEW+echo.NEW+diagonal.NEW+corner.NEW+silence.NEW+exact.NEW+probe.NEW+live.NEW+sample.NEW+report_stage.NEW+reach_stage.NEW+single_stage.NEW+pivot_stage.NEW+prior.NEW)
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
                loc[ident]=('reread/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+['RHRereadJoint']


def make_driver(base,leaves):
    driver=prior.make_driver(base,leaves).replace('"weave-', '"reread-')
    start='namespace WeaveSyntax'
    end='end WeaveSyntax'
    require(driver.count(start)==driver.count(end)==driver.count('WeaveSyntax.check checked')==1,
            'changed prior syntax check')
    scan=driver[driver.index(start):driver.index(end)+len(end)]
    # Keep the previous point-only check intact. The older RawRead and Match
    # tests quantify over relation pairs internally. Their definitions and
    # closures are separately checked against the immutable previous ledger.
    extra=scan.replace('WeaveSyntax','RereadSyntax')
    extra=extra[:extra.index('private def defs')] + """
private def defs : List Name := [`Contact.A, `Contact.Agree, `Contact.Row] ++
  [`SharedContact, `ContactPath, `PathMatch, `CrossReading, `PathSum,
    `PathOpposite, `PathLevel, `PointReturn].map (ns ++ ·)
private def cells := [`Contact.Match, ns ++ `RawRead]
""" + extra[extra.index('private def inputRelation'):]
    extra=extra.replace('if defs.contains k &&',"""
    if k == ns ++ `PointReturn && a.size == 4 && a[0]! == carrier &&
        a[1]!.isAppOfArity (ns ++ `PointReturn) 2 && a[1]!.getAppArgs[0]! == carrier &&
        inputRelation a[1]!.getAppArgs[1]! && a[2]! == point && a[3]! == point then return
    if (defs.contains k || cells.contains k) &&""")
    extra=extra.replace('`PointReturn, `TestAt','`ContactTransport, `TestAt')
    # Reject explicit transformation binders, even though Match is an
    # allowed cell atom in the surrounding point quantifiers.
    a=extra.index('  for k in [`weave_criterion')
    b=extra.index('    let some',a)
    c=extra.index('    let body ← if',b)
    d=extra.index('      unless t.isForall',c)
    extra=extra[:a]+"""  let inputs := [`reread_select,`reread_inputs,`reread_supply,`reread_recover,
    `reread_paths,`reread_boundary,`reread_joint,`reread_square,`reread_directions,
    `reread_point,`reread_axis,`reread_order,`reread_transpose,`reread_symmetries]
  for k in [`reread_criterion,`reread_marked,`reread_datum] ++ inputs do
"""+extra[b:c]+"    let body ← if inputs.contains k then do\n"+extra[d:]
    extra=extra[:extra.index('  IO.println')]+"""  IO.println "Checked cell-return hypotheses with Match and RawRead. No explicit motion parameters."
end RereadSyntax"""
    return driver.replace(scan,scan+'\n'+extra).replace('WeaveSyntax.check checked',
        'WeaveSyntax.check checked\n  RereadSyntax.check checked')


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
        (base.BUILD/'reread-roots').write_text('\n'.join(roots))
        (base.BUILD/'reread-groups').write_text('\n'.join(
            label+' '+replay.NS+'reread_'+label for label in GROUPS))
        (base.BUILD/'RereadCheck.lean').write_text(driver)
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
        for layer in (anchor,row,packet,polar,gauge,recovery,incidence,inward,shared,basis,normalize,echo,diagonal,corner,silence,exact,probe,live,sample,report_stage,reach_stage,single_stage,pivot_stage,prior):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','RereadCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'reread-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = []
POINT = prior.POINT
REQUIRES = {
    'names':"p",
    'pin':"total p q ea eb ab xu xv",
    'equal':"cells",
    'contact':"cells",
    'second':"sym p q first xu xv",
    'saturate':"sym p",
    'square':"cells a",
    'missing':"sym quiet et kt xi kx",
    'shared':"sym ee run quiet kt et xi kx",
    'dense':"sym ee run quiet kt xi kx",
    'orbit':"cells quiet a a a",
    'columns':"orbit a a a",
    'reciprocal':"sym reg a a a",
    'agree':"sym orbit a",
    'blank':"sym orbit a a",
    'directions':"cells",
    'cases':"sym total blank fixed",
    'resolve':"sym total blank cases",
    'definite':"sym blank point a",
    'recognize':"sym total diag",
    'point':"cells quiet",
    'axis':"cells quiet fixed a",
    'invariant':"",
    'order':"cells",
    'recover':"h",
    'path_pair':"sym cover orbit a a a",
    'product':"id axis ee a",
    'paths':"h",
    'exchange':"ee comm pairs a a a a a a",
    'value':"sym ee run ax p ey xz",
    'rename':"sym ee run r zw",
    'null':"sym zy zz",
    'switch':"sym ee run comm ax by' r",
    'transpose':"cells",
    'symmetries':"cells",
    'supply':"h",
    'inputs':"h",
    'necessary':"s",
    'criterion':"",
    'equiv':"",
    'marked':"",
    'datum':"",
    'boundary':"h",
    'fold':"s",
    'select':"h",
    'exists':"",
    'joint':"h"
}
GROUPS=list(REQUIRES)
USES = {
    'names':"am_refl frame_direction am_along am_rev",
    'pin':"RawRead Paired Row",
    'equal':"self_return_iff raw_whole raw_of_match raw_chain raw_flip",
    'contact':"self_return_iff raw_whole repeat_paired sc_refl",
    'second':"Paired Row",
    'saturate':"repeat_paired sc_swap reread_names",
    'square':"self_return_iff raw_whole am_refl recovery_axis reread_saturate repeat_paired sc_join reread_pin reread_second",
    'missing':"local_incidence",
    'shared':"reread_missing contact_reach frame_direction repeat_paired incidence_pin am_refl reread_names",
    'dense':"reread_shared contact_reach frame_direction local_incidence repeat_paired sc_join rb_shift_back",
    'orbit':"self_return_iff raw_whole reread_dense local_incidence ge_touch frame_direction reread_names am_rev",
    'columns':"Paired",
    'reciprocal':"local_incidence",
    'agree':"am_refl sc_row repeat_paired",
    'blank':"am_refl",
    'directions':"self_return_iff reread_reciprocal pivot_transfer reread_columns reread_orbit reread_agree reread_equal raw_whole am_refl",
    'cases':"report_silent step_fixed",
    'resolve':"am_refl",
    'definite':"report_silent",
    'recognize':"am_refl am_rev ge_touch frame_direction",
    'point':"self_return_iff reread_orbit raw_whole reread_blank cancel_fixed reread_definite reread_recognize reread_resolve reread_cases report_fixed",
    'axis':"self_return_iff reread_orbit raw_whole reread_cases reread_blank reread_square am_refl",
    'invariant':"repeat_paired",
    'order':"hs_pair_order reread_equal reread_invariant self_return_iff raw_whole repeat_paired reread_pin sc_join",
    'recover':"self_return_iff reread_orbit raw_whole reread_blank reread_point reread_resolve reread_cases reread_columns reread_definite reread_directions reread_axis",
    'path_pair':"incidence_pair weave_id",
    'product':"incidence_lift",
    'paths':"reread_recover single_blank report_internal pivot_flat pivot_transfer single_missing reach_bridge reach_total reach_cases reread_product weave_id reread_path_pair reread_orbit",
    'exchange':"weave_partner repeat_paired",
    'value':"raw_of_match raw_second rb_shift_back sc_swap repeat_paired",
    'rename':"raw_of_match frame_direction am_along rw_column",
    'null':"RawRead Origin",
    'switch':"contact_reach frame_direction reread_null sc_origin reread_rename reread_value repeat_paired raw_unique",
    'transpose':"self_return_iff raw_whole raw_involution repeat_paired am_refl reread_value raw_unique reread_pin sc_join reread_switch",
    'symmetries':"reread_transpose reread_order",
    'supply':"reread_recover reread_paths hs_pair_order reread_transpose reread_exchange weave_difference incidence_unique weave_mark pivot_flat pivot_transfer weave_roots",
    'inputs':"weave_inputs reread_supply",
    'necessary':"recovery_tests weave_necessary reread_reciprocal pivot_transfer weave_old hs_pair_order weave_prior cancel_fixed reread_transpose",
    'criterion':"reread_necessary normalize_criterion reread_inputs",
    'equiv':"normalize_criterion reread_criterion",
    'marked':"normalize_mark and_congr reread_equiv",
    'datum':"hs_exact_criterion exists_congr reread_marked",
    'boundary':"rax_solution reread_necessary reread_criterion reread_transpose",
    'fold':"reread_necessary reread_supply hs_member_rule exact_upgrade",
    'select':"reread_inputs reread_fold normalize_select",
    'exists':"hs_direct_datum reread_datum reread_select",
    'joint':"reread_select single_rank hs_member_rule"
}
MATCHES = {'reread_null.match_1':['reread_null'],
           'reread_resolve.match_1':['reread_resolve','reread_axis','reread_recognize']}

def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('reread/')}
    wanted={ns+'reread_'+name for name in REQUIRES}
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
            key=n[len(ns+'reread_'):]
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
        todo=[ns+'reread_'+label]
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
                       'PathMatch','pivot_inputs','pivot_supply','pivot_necessary','reread_inputs','weave_inputs','weave_supply','weave_back','weave_necessary','weave_criterion','recovery_tests','exact_upgrade','echo_contact','report_direction',
                       'report_iff','report_supply','sample_twice','normalize_necessary','sample_inputs',
                       'reach_necessary','single_necessary','reach_gap','reach_inputs','single_gap',
                       'single_supply','single_inputs','reach_supply','reach_recover','report_inputs'}
            require(not forbidden & short,'previous criterion used '+label+' '+repr(forbidden & short))
        if label in GROUPS[:GROUPS.index('inputs')]:
            require(not {'pivot_unit','pivot_gap','pivot_three','pivot_spread','pivot_restrict',
                         'reread_necessary','reread_criterion'} & short,'unit step used '+label)
        if label in ('square','order','transpose','symmetries','contact','equal'):
            forbidden={'PointReturn','KeepsShared','ContactPath','CrossReading','SharedContact',
                'pivot_transfer','report_fixed','reach_bridge','single_blank','reread_paths','reread_orbit'}
            require(not forbidden & short,'geometric assumption used '+label+' '+repr(forbidden & short))
        if label in ('directions','recover','axis','point','orbit','paths','square','dense'):
            forbidden={'reread_invariant','reread_order','reread_transpose','reread_switch','hs_pair_order',
                       'weave_old','weave_prior','weave_difference','weave_roots'}
            require(not forbidden & short,'commutation used '+label+' '+repr(forbidden & short))
        if label in ('recover','axis','point','orbit','directions'):
            forbidden={'single_blank','single_missing','reach_bridge','ContactPath','CrossReading','reread_paths'}
            require(not forbidden & short,'later geometry used '+label+' '+repr(forbidden & short))
    return data,binders,table(listing)


def criterion(ns,data,binders):
    """Count expanded definitions of actual hypotheses. RawRead includes relation quantifiers."""
    cells=['Contact.Row','Contact.A','Contact.Motion','Contact.Paired','Contact.Match',
           'Concise.NativeIncidencePlane.Origin','RawRead']
    core=cells+['PointReturn','Contact.Agree']
    normal=core+['CrossReading']
    marked=normal+['SharedContact','ContactPath','PathMatch','PathSum','PathOpposite','PathLevel']
    goals=[(n,'cells',cells) for n in ('square','axis','directions','point','order','transpose','symmetries')]
    goals+=[('recover','h',core)]
    goals+=[(n,'h',normal) for n in ('paths','supply','inputs','boundary')]
    goals+=[('select','h',marked),('joint','h',marked)]
    out=[['theorem','hypothesis','definition','use','direct_definition_dependencies']]
    logic={'And','Or','Not','Iff','False','Exists'}
    for label,var,names in goals:
        key=ns+'reread_'+label
        refs=[ds for v,p,_,ds in binders[key][1] if p and v==var]
        require(len(refs)==1,'missing comparison hypothesis '+label)
        direct=set(refs[0])
        must={'Contact.A','Contact.Match',ns+'RawRead'}
        if var=='h':
            must.add(ns+'PointReturn')
            if label!='recover':
                must.update({'Contact.Agree',ns+'CrossReading'})
        require(must<=direct,'missing direct test '+label)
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
        expected={n if '.' in n else ns+n:n for n in names}
        require(used==expected.keys(),'changed comparison definitions '+label+' '+repr(used^expected.keys()))
        for k,n in expected.items():
            out.append(['reread_'+label,var,n,'direct' if k in direct else 'expanded',
                        c.show(sorted(expected[d] for d in data[k][3] if d in used))])
    return table(out)


def historical(ns,binders):
    """Internal comparisons only. Keep exact historical status as a separate column."""
    source=list(csv.reader(io.StringIO((prior.OUT/'claims.tsv').read_text()),delimiter='\t'))
    rows=[source[0][:-2]+['reread']+source[0][-2:]]
    require(all(ns+'reread_'+key in binders for key in ('inputs','criterion','fold','select','exists','joint')),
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
    require(digest(stored)=='56314e7890b31c23d879075b484da610c1e61d6f2131c6eb89c884be2d06d2ab',
            'unexpected weave checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('reread/')}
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
    totals=dict(weave_sha256=digest(stored),kernel_sha256=digest(raw),
        files={str(p.relative_to(ROOT)):digest(p.read_bytes()) for p in sources},
        modules=NEW,extra_definitions=len(DEFS),generated_match_helpers=len(MATCHES),extra_theorems=len(REQUIRES),
        previous_point_formulas=POINT+['Contact.A','Contact.Agree','Contact.Row'],
        relation_quantifiers=['Contact.Match','RawRead'],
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
        require((OUT/name).read_bytes()==value,'stale reread '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed reread kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified exact cell return and selection with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

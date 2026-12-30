"""Replay construction of missing outputs and selection from completed comparisons."""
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
import check_reread as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'finish'
OUT = ROOT/'verification'/'finish'
NEW = ['RHFinish'+k for k in (
    'Silent Cross Output Match Compare Back Step Inputs Criterion Closure').split()]


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected finish module')
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+shared.NEW+basis.NEW+normalize.NEW+echo.NEW+diagonal.NEW+corner.NEW+silence.NEW+exact.NEW+probe.NEW+live.NEW+sample.NEW+report_stage.NEW+reach_stage.NEW+single_stage.NEW+pivot_stage.NEW+weave_stage.NEW+prior.NEW)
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
                loc[ident]=('finish/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+['RHFinishClosure']


def make_driver(base,leaves):
    driver=prior.make_driver(base,leaves).replace('"reread-', '"finish-')
    start='namespace RereadSyntax'
    end='end RereadSyntax'
    require(driver.count(start)==driver.count(end)==driver.count('RereadSyntax.check checked')==1,
            'changed prior syntax check')
    scan=driver[driver.index(start):driver.index(end)+len(end)]
    extra=scan.replace('RereadSyntax','FinishSyntax').replace('PathMatch, `CrossReading,','PathMatch,')
    i=extra.index('  let inputs := [`reread_select')
    j=extra.index('    let some',i)
    extra=extra[:i]+"""  let inputs := [`finish_select,`finish_inputs,`finish_supply,`finish_frame,`finish_step,
    `finish_normal,`finish_translation,`finish_boundary,`finish_name,`finish_tag]
  for k in [`finish_criterion,`finish_marked,`finish_datum] ++ inputs do
"""+extra[j:]
    extra=extra[:extra.index('  IO.println')]+"""  IO.println "Checked completed comparisons without CrossReading or motion inputs."
end FinishSyntax"""
    return driver.replace(scan,scan+'\n'+extra).replace('RereadSyntax.check checked',
        'RereadSyntax.check checked\n  FinishSyntax.check checked')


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
        (base.BUILD/'finish-roots').write_text('\n'.join(roots))
        (base.BUILD/'finish-groups').write_text('\n'.join(
            label+' '+replay.NS+'finish_'+label for label in GROUPS))
        (base.BUILD/'FinishCheck.lean').write_text(driver)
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
        for layer in (anchor,row,packet,polar,gauge,recovery,incidence,inward,shared,basis,normalize,echo,diagonal,corner,silence,exact,probe,live,sample,report_stage,reach_stage,single_stage,pivot_stage,weave_stage,prior):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','FinishCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'finish-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = []
POINT = prior.POINT
REQUIRES = {
    'fix':"sym flat reg target split resolve zero ee law quiet fs xe silent",
    'inverse':"sym flat reg target split resolve zero ee law eq quiet de df",
    'double':"sym flat reg target split resolve zero ee law eq quiet fs xt silent miss",
    'joint':"sym flat reg resolve eq ee fs visible ea fb ai bj",
    'cross':"sym flat reg target resolve cases eq quiet ee fs visible ea fb",
    'left':"sym flat reg resolve cross ke eu read",
    'right':"sym flat reg resolve cross de df ea",
    'anchor':"sym flat reg target resolve cross ee de df",
    'complete':"sym flat reg resolve cross de df rule a a a",
    'name':"cells ke ea",
    'tag':"cells quiet a",
    'weak':"cells tag sym flat reg law a a a a a a a",
    'separate':"flat reg ik ia ib ab",
    'compare':"sym flat reg target split resolve zero ee tag law test run a a a a a a a a",
    'back':"sym flat reg resolve target zero ee whole tag law a a a a a a a a a a a a a a",
    'small':"h",
    'step':"h",
    'translation':"h",
    'normal':"h",
    'supply':"h",
    'frame':"h",
    'inputs':"h",
    'necessary':"s",
    'criterion':"",
    'equiv':"",
    'marked':"",
    'datum':"",
    'boundary':"h",
    'fold':"s",
    'select':"h",
    'exists':""
}
GROUPS=list(REQUIRES)
USES = {
    'fix':"single_pin reach_quiet reach_contact reach_off corner_one reach_read",
    'inverse':"reach_quiet reach_self reach_project reach_read finish_fix",
    'double':"reach_quiet reach_off finish_inverse",
    'joint':"reach_quiet",
    'cross':"reach_quiet finish_joint reach_read",
    'left':"reach_project",
    'right':"reach_project",
    'anchor':"reach_project reach_self finish_right",
    'complete':"finish_left finish_right corner_name",
    'name':"self_return_iff raw_whole reread_null reread_value raw_contact",
    'tag':"self_return_iff raw_whole reread_agree reread_orbit raw_chain raw_flip finish_name raw_of_match",
    'weak':"self_return_iff reach_quiet raw_chain raw_flip finish_name",
    'separate':"ge_touch",
    'compare':"finish_separate raw_chain raw_flip finish_fix reach_quiet raw_unique raw_of_match",
    'back':"raw_whole reach_self reach_quiet raw_of_match raw_chain reach_read reach_unique reread_rename raw_flip",
    'small':"reread_recover single_blank report_internal pivot_flat pivot_transfer reach_quiet finish_double finish_cross reach_cases finish_joint finish_anchor",
    'step':"reread_recover finish_small finish_weak finish_tag pivot_flat pivot_transfer",
    'translation':"reread_recover single_blank report_internal pivot_flat pivot_transfer self_return_iff finish_tag finish_back finish_weak finish_compare raw_whole finish_step finish_complete",
    'normal':"finish_translation reread_paths reread_recover report_internal pivot_flat weave_id incidence_pair incidence_lift",
    'supply':"finish_translation",
    'frame':"sample_supply report_supply reach_supply pivot_supply weave_supply reread_supply finish_supply corner_cases silence_supply live_supply echo_contact echo_quiet diag_tests diag_reflect diag_predecessor diag_slide hs_pair_order diag_products diag_turn diag_agreement",
    'inputs':"finish_frame finish_step self_return_iff finish_normal",
    'necessary':"reread_necessary finish_translation",
    'criterion':"finish_necessary normalize_criterion finish_inputs",
    'equiv':"normalize_criterion finish_criterion",
    'marked':"normalize_mark finish_equiv",
    'datum':"hs_exact_criterion finish_marked",
    'boundary':"finish_normal finish_step finish_frame self_return_iff finish_equiv",
    'fold':"finish_necessary hs_face_order hs_both_inputs finish_supply pivot_supply weave_supply reread_supply sample_supply report_supply reach_supply echo_contact hs_member_rule normalize_fixed echo_orbit",
    'select':"normalize_select finish_inputs finish_fold",
    'exists':"hs_direct_datum finish_datum finish_select"
}
MATCHES = {'finish_inverse.match_1':['finish_inverse']}


def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('finish/')}
    wanted={ns+'finish_'+name for name in REQUIRES}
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
            key=n[len(ns+'finish_'):]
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
        todo=[ns+'finish_'+label]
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
        if label in GROUPS[:GROUPS.index('frame')]:
            forbidden={'PathTurn','hs_pair_order','reread_invariant','reread_transpose','reread_order',
                       'diag_turn','diag_slide','echo_contact','echo_step','diag_agreement','ReturnedCell',
                       'reread_inputs','weave_inputs','pivot_inputs','live_inputs','single_inputs','reread_supply'}
            require(not forbidden & short,'order or turn used '+label+' '+repr(forbidden & short))
            if label!='normal':
                # reread_orbit constructs SharedContact. It uses no path or normalization.
                forbidden={'KeepsShared','ContactPath','Normalizes','reread_paths'}
                if label not in ('tag','small','step','translation','supply'):
                    forbidden.add('SharedContact')
                require(not forbidden & short,'normalization used '+label+' '+repr(forbidden & short))
            if label in ('fix','inverse','double','joint','cross','left','right','compare','weak','back','tag','name','separate','anchor','complete'):
                require('LocalStep' not in short,'displacement used '+label)
            if label in ('small','step','anchor'):
                forbidden={'finish_back','finish_translation','finish_complete','finish_compare',
                           'reach_unique','single_fix','single_double','single_inverse'}
                require(not forbidden & short,'full comparison used '+label+' '+repr(forbidden & short))
            if label in ('joint','cross'):
                require(not {'CrossReading','LocalAnchor','LocalStep'} & short,'axis construction used conclusions')
        if label in ('inputs','frame'):
            require(not {'reread_inputs','weave_inputs','pivot_inputs','live_inputs',
                         'corner_inputs','diag_inputs'} & short,'used old motion result '+label)
    return data,binders,table(listing)


def criterion(ns,data,binders):
    """Count expanded definitions of actual hypotheses. RawRead includes relation quantifiers."""
    cells=['Contact.Row','Contact.A','Contact.Motion','Contact.Paired','Contact.Match',
           'Concise.NativeIncidencePlane.Origin','RawRead']
    core=cells+['PointReturn','Contact.Agree']
    marked=core+['SharedContact','ContactPath','PathMatch','PathSum','PathOpposite','PathLevel']
    goals=[(n,'cells',cells) for n in ('name','tag','weak')]
    goals+=[('small','h',core+['CrossReading'])]
    goals+=[(n,'h',core) for n in ('step','translation','normal','supply','frame','inputs','boundary')]
    goals+=[('select','h',marked)]
    out=[['theorem','hypothesis','definition','use','direct_definition_dependencies']]
    logic={'And','Or','Not','Iff','False','Exists'}
    for label,var,names in goals:
        key=ns+'finish_'+label
        refs=[ds for v,p,_,ds in binders[key][1] if p and v==var]
        require(len(refs)==1,'missing comparison hypothesis '+label)
        direct=set(refs[0])
        must={'Contact.A','Contact.Match',ns+'RawRead'}
        if var=='h':
            must.add(ns+'PointReturn')
            must.add('Contact.Agree')
            if label=='small':
                must.add(ns+'CrossReading')
        require(must<=direct,'missing direct test '+label)
        stop=logic|({'Eq'} if label=='select' else set())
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
            out.append(['finish_'+label,var,n,'direct' if k in direct else 'expanded',
                        c.show(sorted(expected[d] for d in data[k][3] if d in used))])
    return table(out)


def historical(ns,binders):
    """Internal comparisons only. Keep exact historical status as a separate column."""
    source=list(csv.reader(io.StringIO((prior.OUT/'claims.tsv').read_text()),delimiter='\t'))
    rows=[source[0][:-2]+['finish']+source[0][-2:]]
    require(all(ns+'finish_'+key in binders for key in ('inputs','criterion','fold','select','exists','step','boundary')),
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
    require(digest(stored)=='345d0510cb351d89fd1ffcee04df526b06573b5a47ff51f1a2e568cba3d7d702',
            'unexpected reread checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('finish/')}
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
    totals=dict(reread_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale finish '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed finish kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified completed comparisons and selection with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

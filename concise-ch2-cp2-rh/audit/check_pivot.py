"""Audit disjoint comparisons from column transfer and a return step at the unit."""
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
import check_single as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'pivot'
OUT = ROOT/'verification'/'pivot'
NEW = ['RHPivot'+k for k in (
    'Columns Unit Spread Inputs Size Criterion Closure Joint').split()]


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected pivot module')
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+shared.NEW+basis.NEW+normalize.NEW+echo.NEW+diagonal.NEW+corner.NEW+silence.NEW+exact.NEW+probe.NEW+live.NEW+sample.NEW+report_stage.NEW+reach_stage.NEW+prior.NEW)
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
                loc[ident]=('pivot/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+['RHPivotJoint','RHPivotSize']


def make_driver(base,leaves):
    driver=prior.make_driver(base,leaves).replace('"single-', '"pivot-')
    start='namespace SingleSyntax'
    end='end SingleSyntax'
    require(driver.count(start)==driver.count(end)==driver.count('SingleSyntax.check checked')==1,
            'changed prior syntax check')
    scan=driver[driver.index(start):driver.index(end)+len(end)]
    extra=scan.replace('SingleSyntax','PivotSyntax').replace('`single_', '`pivot_').replace(
        'Checked all single inputs','Checked all pivot inputs')
    extra=extra.replace('`pivot_recover,', '`pivot_recover,`pivot_two,`pivot_three,')
    require(extra.count('`pivot_two')==extra.count('`pivot_three')==2,'missing size check')
    require(extra.count('`pivot_joint')==2 and extra.count('`KeepsShared')==1,'missing input scan')
    return driver.replace(scan,scan+'\n'+extra).replace('SingleSyntax.check checked',
        'SingleSyntax.check checked\n  PivotSyntax.check checked')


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
        (base.BUILD/'pivot-roots').write_text('\n'.join(roots))
        (base.BUILD/'pivot-groups').write_text('\n'.join(
            label+' '+replay.NS+'pivot_'+label for label in GROUPS))
        (base.BUILD/'PivotCheck.lean').write_text(driver)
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
        for layer in (anchor,row,packet,polar,gauge,recovery,incidence,inward,shared,basis,normalize,echo,diagonal,corner,silence,exact,probe,live,sample,report_stage,reach_stage,prior):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','PivotCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'pivot-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = []
POINT = prior.POINT
REQUIRES = {
    'column':'carry xt ys xy','transfer':'carry a a a','direction':'sym carry xt ys xy lx',
    'flat':'sym carry a a a','carry':'sym resolve gap a a a',
    'restrict':'sym point resolve gap ee a a','keep':'carry unique a a a',
    'unit':'sym resolve carry step cover ee a a','edge':'sym reg atR ri ki a a',
    'spread':'sym reg span unit ee kt a a','gap':'sym resolve carry step span cover ee a a a',
    'recover':'h','neighbor':'sym reg ri ki pair','two':'h','middle':'sym ys off ya','three':'h',
    'supply':'h','inputs':'h','necessary':'s',
    'criterion':'','equiv':'','marked':'','datum':'','fold':'s','select':'h','exists':'','joint':'h'
}
GROUPS=list(REQUIRES)
USES = {
    'column':'A Row','transfer':'pivot_column','direction':'pivot_column pivot_transfer ge_touch',
    'flat':'pivot_direction','carry':'single_transfer single_flat single_path_dir',
    'restrict':'single_unique reach_cases inward_blank','keep':'pivot_column single_live',
    'unit':'normalize_second single_shared pivot_keep pivot_flat pivot_transfer sample_identity',
    'edge':'reach_extend normalize_pin inward_chain shared_send','spread':'pivot_edge',
    'gap':'pivot_unit pivot_spread normalize_rebase echo_name',
    'recover':'single_unit single_blank single_missing reach_bridge reach_total pivot_flat pivot_transfer',
    'neighbor':'reach_extend normalize_flip incidence_pin','two':'pivot_recover pivot_neighbor',
    'middle':'incidence_unique echo_name incidence_pin normalize_flip single_live',
    'three':'pivot_two pivot_middle single_unit',
    'supply':'pivot_recover pivot_gap','inputs':'pivot_supply reach_inputs',
    'necessary':'single_necessary pivot_carry pivot_restrict',
    'criterion':'pivot_inputs pivot_necessary normalize_criterion',
    'equiv':'pivot_criterion normalize_criterion','marked':'pivot_equiv normalize_mark',
    'datum':'pivot_marked hs_exact_criterion','fold':'pivot_necessary pivot_supply exact_upgrade hs_member_rule',
    'select':'pivot_fold pivot_inputs normalize_select','exists':'pivot_datum pivot_select hs_direct_datum',
    'joint':'single_rank pivot_select hs_member_rule'
}
MATCHES = {}

def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('pivot/')}
    wanted={ns+'pivot_'+name for name in REQUIRES}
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
            key=n[len(ns+'pivot_'):]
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
        todo=[ns+'pivot_'+label]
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
                       'report_iff','report_supply','sample_twice','normalize_necessary','sample_inputs',
                       'reach_necessary','single_necessary','reach_gap','reach_inputs','single_gap',
                       'single_supply','single_inputs','reach_supply','reach_recover','report_inputs'}
            require(not forbidden & short,'previous criterion used '+label+' '+repr(forbidden & short))
        if label in ('column','transfer','direction','flat'):
            require(not {'ContactPath','SharedContact','CrossReading','Agree','PointReturn',
                         'reach_bridge','reach_total','reach_cases'} & short,'path used in static result '+label)
        if label in ('keep','unit','edge','spread','gap'):
            require(not {'CrossReading','PointReturn','single_unit','single_blank','single_missing',
                         'reach_bridge','reach_total','pivot_recover','single_flat','single_transfer'} & short,
                    'downstream construction used for propagation '+label)
        if label in ('two','three','neighbor','middle','recover'):
            require(not {'pivot_keep','pivot_unit','pivot_gap','KeepsShared','single_flat',
                         'single_transfer','reach_flat','reach_transfer'} & short,'unit step used for coverage')
    return data,binders,table(listing)


def criterion(ns,data,binders):
    """Count definitions used by the *hypothesis* independently of its proof and conclusion."""
    base=['Contact.Row','Contact.A','Contact.Agree','SharedContact','ContactPath']
    goals=[('supply','h',base+['CrossReading']),
           ('inputs','h',base+['CrossReading']),('recover','h',base+['CrossReading']),
           ('two','h',base+['CrossReading']),('three','h',base+['CrossReading']),
           ('joint','h',base+['CrossReading','PathMatch','PathSum','PathOpposite','PathLevel']),
           ('select','h',base+['CrossReading','PathMatch','PathSum','PathOpposite','PathLevel'])]
    out=[['theorem','hypothesis','definition','use','direct_definition_dependencies']]
    logic={'And','Or','Not','Iff','False','Exists'}
    for label,var,names in goals:
        key=ns+'pivot_'+label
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
            out.append(['pivot_'+label,var,n,'direct' if k in direct else 'expanded',
                        c.show(sorted(expected[d] for d in data[k][3] if d in used))])
    return table(out)


def historical(ns,binders):
    """Internal comparisons only. Keep exact historical status as a separate column."""
    source=list(csv.reader(io.StringIO((prior.OUT/'claims.tsv').read_text()),delimiter='\t'))
    rows=[source[0][:-2]+['pivot']+source[0][-2:]]
    require(all(ns+'pivot_'+key in binders for key in ('inputs','criterion','fold','select','exists','joint')),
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
    require(digest(stored)=='e1db36ec30ccb32b7ea6eac69bff76c78593b82aca875d04a8e67bdd86fc8d64',
            'unexpected single checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('pivot/')}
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
    totals=dict(single_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale pivot '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed pivot kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified the unit return proofs with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

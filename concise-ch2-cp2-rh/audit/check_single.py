"""Audit recovery of two-input comparisons and diagonal facts from the one-input test."""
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
import check_reach as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'single'
OUT = ROOT/'verification'/'single'
NEW = ['RHSingle'+k for k in (
    'Transport Shared Unit Diagonal Inputs Criterion Closure Phase Parity Conjugate Joint').split()]


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected single module')
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+shared.NEW+basis.NEW+normalize.NEW+echo.NEW+diagonal.NEW+corner.NEW+silence.NEW+exact.NEW+probe.NEW+live.NEW+sample.NEW+report_stage.NEW+prior.NEW)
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
                loc[ident]=('single/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+['RHSingleJoint']


def make_driver(base,leaves):
    driver=prior.make_driver(base,leaves).replace('"reach-', '"single-')
    start='namespace ReachSyntax'
    end='end ReachSyntax'
    require(driver.count(start)==driver.count(end)==driver.count('ReachSyntax.check checked')==1,
            'changed prior syntax check')
    scan=driver[driver.index(start):driver.index(end)+len(end)]
    extra=scan.replace('ReachSyntax','SingleSyntax').replace('`reach_', '`single_').replace(
        'Checked all reach inputs','Checked all single inputs')
    require(extra.count('`single_joint')==2 and extra.count('`KeepsShared')==1,'missing input scan')
    return driver.replace(scan,scan+'\n'+extra).replace('ReachSyntax.check checked',
        'ReachSyntax.check checked\n  SingleSyntax.check checked')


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
        (base.BUILD/'single-roots').write_text('\n'.join(roots))
        (base.BUILD/'single-groups').write_text('\n'.join(
            label+' '+replay.NS+'single_'+label for label in GROUPS))
        (base.BUILD/'SingleCheck.lean').write_text(driver)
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
        for layer in (anchor,row,packet,polar,gauge,recovery,incidence,inward,shared,basis,normalize,echo,diagonal,corner,silence,exact,probe,live,sample,report_stage,prior):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','SingleCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'single-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = []
POINT = prior.POINT
REQUIRES = {
    'stable':'sym resolve sj nn','pull':'gap same xt ys lt mt',
    'test':'sym resolve gap same xt ys ts lt','tests':'sym resolve gap same xt ys ts',
    'reverse':'sym resolve gap same share ef','same':'sym resolve gap xt ys xy',
    'flat':'sym resolve gap a a a','transfer':'sym resolve gap a a a',
    'live':'xu xi','path_dir':'flat xi uj xu','unique':'sym resolve keep xi xu xv',
    'near':'sym resolve flat reg keep ak kt xi zi xu zv ax',
    'far':'sym resolve flat reg keep ak kt xi zi xu zv',
    'shared':'sym resolve flat reg keep ak kt xi zi xu zv','gap':'sym resolve gap a a a',
    'unit':'point resolve check','blank':'split resolve eq','rich':'sym reg split thin',
    'pin':'sym flat reg split resolve ee xe keep',
    'fix':'sym flat reg target split resolve zero ee law quiet fs xe silent',
    'inverse':'sym flat reg target split resolve zero ee law eq quiet de df',
    'double':'sym flat reg target split resolve zero ee law eq quiet fs xt silent miss',
    'corner':'sym flat reg target split resolve zero ee law eq quiet ff de df',
    'missing':'sym flat reg target split resolve zero ee law eq','split':'sym point resolve bad',
    'forget':'common a a a','supply':'h','recover':'h','inputs':'h','necessary':'s',
    'criterion':'','equiv':'','marked':'','datum':'','fold':'s','select':'h','exists':'',
    'phase':'w hi neg hz','count':'w hm','parity':'w neg hm','lock':'w det law minor lock',
    'product':'w hx hy xy','twist':'w a a','rank':'w','joint':'h'
}
GROUPS=list(REQUIRES)
USES = {
    'stable':'reach_contact reach_stable','pull':'SharedContact ContactPath','test':'single_stable single_pull ge_touch',
    'tests':'single_test','reverse':'single_tests','same':'single_reverse','flat':'single_same',
    'transfer':'single_pull single_same','live':'ContactPath','path_dir':'local_incidence',
    'unique':'reach_stable ge_touch','near':'single_unique single_path_dir',
    'far':'single_near single_path_dir','shared':'single_live single_far reach_contact rw_column',
    'gap':'single_shared single_flat single_transfer','unit':'reach_cases SharedContact',
    'blank':'Agree Origin','rich':'reach_thin','pin':'single_rich reach_stable',
    'fix':'single_pin reach_unique reach_project','inverse':'single_fix reach_self',
    'double':'single_inverse reach_unique','corner':'single_inverse reach_read corner_one reach_unique',
    'missing':'single_double single_corner reach_contact','split':'report_internal',
    'forget':'ContactPath','supply':'single_unit single_blank single_missing single_gap report_internal',
    'recover':'single_supply reach_recover','inputs':'single_supply reach_inputs',
    'necessary':'single_forget single_split reach_necessary','criterion':'single_inputs single_necessary normalize_criterion',
    'equiv':'single_criterion normalize_criterion','marked':'single_equiv normalize_mark',
    'datum':'single_marked hs_exact_criterion','fold':'single_necessary single_supply exact_upgrade hs_member_rule',
    'select':'single_fold single_inputs normalize_select','exists':'single_datum single_select hs_direct_datum',
    'phase':'polar_angular_split real_negative ro_norm_sum hp_minor turn_star',
    'count':'rc_induct rc_add_step','parity':'single_count sign_unit rpow_product rpow_unique',
    'lock':'hp_unitary_det hp_minor_unique','product':'norm_mul','twist':'single_product ac_star_product',
    'rank':'turn_exists six_counts single_phase single_parity single_lock single_twist',
    'joint':'single_rank single_select hs_member_rule'
}
MATCHES = {'single_'+n+'.match_1':['single_'+n] for n in
           'double fix pin pull'.split()}
MATCHES['single_pin.match_1'].append('single_inverse')


def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('single/')}
    wanted={ns+'single_'+name for name in REQUIRES}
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
            key=n[len(ns+'single_'):]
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
        todo=[ns+'single_'+label]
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
        if label in GROUPS[:GROUPS.index('inputs')] and label not in ('split','forget'):
            require(not {'KeepsShared','reach_necessary','reach_supply','single_necessary','single_forget',
                         'single_split','single_criterion','reach_gap','reach_inputs','report_inputs'} & short,
                    'old comparison or converse in construction '+label)
        if label in GROUPS[:GROUPS.index('gap')+1]:
            require(not {'CrossReading','PointReturn','single_blank','single_unit','single_inverse',
                         'reach_flat','reach_transfer','reach_same','reach_reverse','reach_up',
                         'reach_recover','reach_bridge','reach_total','reach_cases','reach_project'} & short,
                    'later tests used for two-input recovery '+label)
        if label in ('unit','blank','rich','pin','fix','inverse','double','corner','missing','supply'):
            require(not {'reach_rich','reach_pin','reach_fix','reach_inverse','reach_double','reach_fork',
                         'report_null','reach_recover'} & short, 'previous diagonal used '+label)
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
        key=ns+'single_'+label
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
            out.append(['single_'+label,var,n,'direct' if k in direct else 'expanded',
                        c.show(sorted(expected[d] for d in data[k][3] if d in used))])
    return table(out)


def historical(ns,binders):
    """Internal comparisons only. Keep exact historical status as a separate column."""
    source=list(csv.reader(io.StringIO((prior.OUT/'claims.tsv').read_text()),delimiter='\t'))
    rows=[source[0][:-2]+['single']+source[0][-2:]]
    entries={
        '155':('conjugation-parity-of-the-rank-pair:theorem:antiunitary-determinant-sign','partial',
               'phase parity rank','Signed minors for z and z after conjugation at every unit phase, products at every internal count',
               'No determinant theorem for arbitrary mixing of coordinates or identification with an external real space'),
        '156':('conjugation-parity-of-the-rank-pair:corollary:rank-pair-parity','partial',
               'phase rank','Rank three gives minus the unit and rank two gives the unit for products of the recovered block minors',
               'No real determinant construction for general semilinear maps on the entire carrier and frame'),
        '157':('conjugation-parity-of-the-rank-pair:proposition:compatibility-with-unitary-determinant-lock','partial',
               'lock twist phase rank','Shared determinant rows have unit norm and conjugation by scalar phases preserves the block signs',
               'Scalar phase conjugation only, general matrix conjugation remains open')}
    links=[['key','comparison','theorems','internal_result','boundary']]
    hits={}
    for row in source[1:]:
        grade='-'
        if row[0] in entries:
            key=row[0]
            label,grade,proofs,result,boundary=entries[key]
            require(row[1]=='CDI:'+label and
                    row[2]=='assertion' and row[-2:]==['unmapped','not-assessed'],'wrong historical claim')
            names=['single_'+k for k in proofs.split()+['joint']]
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
    require(digest(stored)=='df076c654e126f4149a58e8f343060483bec3b32ba5d180d7ee113d59d31245c',
            'unexpected reach checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('single/')}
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
    totals=dict(reach_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale single '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed single kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified the single-input proofs with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

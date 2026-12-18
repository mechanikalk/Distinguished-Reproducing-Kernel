"""Replay local comparison, kernel selection and the two-point measurements."""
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
import check_exact as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'probe'
OUT = ROOT/'verification'/'probe'
NEW = ['RHProbe'+k for k in (
    'Rows Geometry Inputs Needed Criterion Closure MetricBounds MetricPairs Measurements').split()]


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected probe module')
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+shared.NEW+basis.NEW+normalize.NEW+echo.NEW+diagonal.NEW+corner.NEW+silence.NEW+prior.NEW)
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
                loc[ident]=('probe/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+['RHProbeMeasurements']


def make_driver(base,leaves):
    driver=prior.make_driver(base,leaves).replace('"exact-', '"probe-')
    start='namespace ExactSyntax'
    end='end ExactSyntax'
    require(driver.count(start)==driver.count(end)==driver.count('ExactSyntax.check checked')==1,
            'changed prior syntax check')
    scan=driver[driver.index(start):driver.index(end)+len(end)]
    extra=scan.replace('ExactSyntax','ProbeSyntax').replace('`exact_', '`probe_')
    extra=extra.replace('`probe_inputs,`probe_supply]', '`probe_inputs,`probe_supply,`probe_agreement,`probe_measurements]')
    extra=extra.replace('the exact classification inputs','the local comparison inputs')
    require(extra.count('`probe_measurements')==2,'missing input scan')
    return driver.replace(scan,scan+'\n'+extra).replace('ExactSyntax.check checked',
        'ExactSyntax.check checked\n  ProbeSyntax.check checked')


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
        (base.BUILD/'probe-roots').write_text('\n'.join(roots))
        (base.BUILD/'probe-groups').write_text('\n'.join(
            label+' '+replay.NS+'probe_'+label for label in GROUPS))
        (base.BUILD/'ProbeCheck.lean').write_text(driver)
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
        for layer in (anchor,row,packet,polar,gauge,recovery,incidence,inward,shared,basis,normalize,echo,diagonal,corner,silence,prior):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','ProbeCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'probe-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = []
POINT = prior.POINT
REQUIRES = {
    'stable':'sym p tb tu tv nn','row':'sym p ks cells test qi qj first',
    'blank':'sym p ij project equalize miss','line':'sym p ks cells test ft quiet',
    'polar':'sym p cells equalize zero et','join':'sym p cells equalize off','geometry':'ij h',
    'supply':'h','inputs':'h','agreement':'h','local':'sym p equalize ks a a a a',
    'uniform':'h a a a a a a','needed':'s','criterion':'','equiv':'','marked':'','datum':'',
    'fold':'s','select':'h','exists':'','metric_compact':'w h',"metric_ball":"w bx by' h",
    'metric_bounds':'w valid','metric_root':'w pin nr','metric_pairs':'w pin valid','measurements':'h'
}
USES = {
    'stable':'echo_cases echo_line','row':'probe_stable echo_separate exact_axis echo_move',
    'blank':'normalize_target ge_touch','line':'probe_row exact_axis echo_quiet',
    'polar':'probe_line echo_line','join':'probe_line normalize_target',
    'geometry':'exact_cells probe_blank probe_polar probe_join',
    'supply':'probe_geometry exact_unit diag_products','inputs':'probe_supply silence_supply corner_cases diag_inputs',
    'agreement':'probe_inputs exact_needed normalize_criterion','local':'exact_two exact_axis',
    'uniform':'exact_uniform echo_cross echo_project silence_transfer diag_unique',
    'needed':'probe_uniform probe_local exact_needed silence_needed',
    'criterion':'probe_inputs probe_needed normalize_criterion','equiv':'probe_criterion normalize_criterion',
    'marked':'probe_equiv normalize_mark','datum':'probe_marked hs_exact_criterion',
    'fold':'probe_needed exact_upgrade hs_member_rule echo_orbit','select':'probe_inputs probe_fold normalize_select',
    'exists':'probe_datum probe_select hs_direct_datum',
    'metric_compact':'form_cauchy affine_multiple','metric_ball':'ball_minimum',
    'metric_bounds':'probe_metric_compact probe_metric_ball','metric_root':'shell_radius',
    'metric_pairs':'probe_metric_root probe_metric_bounds hs_exact_read_unique hs_incident',
    'measurements':'probe_select probe_marked probe_metric_pairs hs_member_rule'
}
GROUPS = list(REQUIRES)
MATCHES = {'probe_'+n+'.match_1':['probe_'+n] for n in 'join local'.split()}


def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('probe/')}
    wanted={ns+'probe_'+name for name in REQUIRES}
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
            key=n[len(ns+'probe_'):]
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
        todo=[ns+'probe_'+label]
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
                'hs_member','shared_motion','normalize_criterion','probe_needed','echo_queries','early_order',
                'silence_needed','probe_uniform','silence_fold','exact_equalize','probe_criterion',
                'exact_criterion','exact_inputs','exact_uniform','exact_two','exact_geometry','exact_assoc'}
            require(not forbidden & short,'downstream dependency '+label+' '+repr(forbidden & short))
        if label in GROUPS[:GROUPS.index('inputs')]:
            restricted={'LocalStep','LocalAnchor','echo_step','echo_agree','Slide','AxisSum','PathTurn',
                        'diag_one','diag_order','diag_tests','diag_turn','diag_inputs','corner_inputs',
                        'corner_cases','diag_total','diag_slide','silence_inputs','silence_second'}
            require(not restricted & short,'motion or frame used '+label+' '+repr(restricted & short))
        if label in GROUPS[:GROUPS.index('geometry')+1]:
            require(not {'CrossReading','diag_products','probe_supply','probe_unit','probe_assoc'} & short,
                    'reading law used before geometry '+label)
        if label in ('supply','inputs'):
            require(not {'exact_reading','diag_order','exact_transfer','exact_fold','silence_classify'} & short,
                    'converse used in forward proof')
    return data,binders,table(listing)


def criterion(ns,data,binders):
    """Count definitions used by the *hypothesis* independently of its proof and conclusion."""
    base=['Contact.Row','Contact.A','Contact.Agree','SharedContact','ContactPath','PathMatch',
          'ExactChange','ReturnedCell']
    goals=[('geometry','h',base),('supply','h',base+['CrossReading']),
           ('inputs','h',base+['CrossReading']),('agreement','h',base+['CrossReading']),
           ('measurements','h',base+['CrossReading','PathSum','PathOpposite','PathLevel']),
           ('select','h',base+['CrossReading','PathSum','PathOpposite','PathLevel'])]
    out=[['theorem','hypothesis','definition','use','direct_definition_dependencies']]
    logic={'And','Or','Not','Iff','False','Exists'}
    for label,var,names in goals:
        key=ns+'probe_'+label
        refs=[ds for v,p,_,ds in binders[key][1] if p and v==var]
        require(len(refs)==1,'missing comparison hypothesis '+label)
        direct=set(refs[0])
        stop=logic|({'Eq'} if label in ('select','measurements') else set())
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
            out.append(['probe_'+label,var,n,'direct' if k in direct else 'expanded',
                        c.show(sorted(expected[d] for d in data[k][3] if d in used))])
    return table(out)


def metric_comparison(ns,binders):
    """Credit only the algebraic part of item 7. External status stays untouched."""
    source=list(csv.reader(io.StringIO((prior.OUT/'claims.tsv').read_text()),delimiter='\t'))
    rows=[source[0][:-2]+['probe']+source[0][-2:]]
    names=['probe_'+k for k in ('metric_compact','metric_ball','metric_bounds','metric_root',
                               'metric_pairs','measurements')]
    require(all(ns+n in binders for n in names),'missing measurement theorem')
    hits=0
    for row in source[1:]:
        grade='-'
        if row[0]=='7':
            require(row[1:4]==['CDI:signed-affine-kernel-calculus:proposition:metric-readout',
                    'assertion','Metric readout'] and row[-2:]==['unmapped','not-assessed'],
                    'wrong historical claim')
            grade='partial'
            row[-2]='mapped'
            hits+=1
        rows.append(row[:-2]+[grade]+row[-2:])
    prev=json.loads((prior.OUT/'totals.json').read_text())['scope']
    count=Counter(r[-2] for r in rows[1:] if r[2]=='assertion')
    require(hits==1 and count=={'mapped':prev['mapped']+1,'unmapped':prev['unmapped']-1},
            'wrong comparison count')
    scope=dict(count,named_assertions=prev['named_assertions'],new_items={'7':'partial'},definition_links=[])
    return table(rows),scope,table([['key','comparison','theorems','internal_result','boundary'],
        ['7','partial',','.join(names),'Symmetric affine pair readings, unique nonnegative roots and endpoints',
         'No identification with real geodesic distance, standard complex coordinates or projective charts']])


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='486ac46ca92be5476365d17eb6438e88ffd51023673dfb31bb2d78d5d40f12d2',
            'unexpected exact checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('probe/')}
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
    out['claims.tsv'],scope,out['measurements.tsv']=metric_comparison(replay.NS,binders)
    sources=[HERE/(m+'.lean') for m in NEW]+[ROOT/'audit'/'PointSyntax.lean.inc',Path(__file__).resolve()]
    totals=dict(exact_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale probe '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed probe kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified the probe proofs with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

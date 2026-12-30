"""Replay the complete register with the signed polar proofs."""
from pathlib import Path
import argparse
import csv
import gzip
import io
import json
import os
import re
from collections import Counter

import check_register as c
import check_anchor as anchor
import check_row as row
import check_packet as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'polar'
OUT = ROOT/'verification'/'polar'
NEW = ['RHPolar'+k for k in ('Turn Speed Factor Jacobian Rate Drift Germ Gap Limit Contrast ContrastAt '
    'ContrastNode Radius Ball ConnectionJet ConnectionForm ConnectionLog ConnectionExterior '
    'ConnectionOmega Connection Phase PhaseReturn AngularParts Angular AngularLinear AngularLaws '
    'Transfer Closure').split()]
GROUPS = ('factor_iff dilation speed jacobian drift limit ball contrast_node phase_return '
          'connection_return radial response closure model').split()
MAP = ROOT/'scope'/'polar.tsv'


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected polar module')
    seen=set(modules()+anchor.NEW+row.NEW+prior.NEW)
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
                loc[ident]=('polar/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+[NEW[-1]]


def make_driver(base,leaves):
    return prior.make_driver(base,leaves).replace('"packet-', '"polar-')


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
        (base.BUILD/'polar-roots').write_text('\n'.join(roots))
        (base.BUILD/'polar-groups').write_text('\n'.join(
            label+' '+replay.NS+'polar_'+label for label in GROUPS))
        (base.BUILD/'PolarCheck.lean').write_text(driver)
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
        base.ROOT=anchor.HERE
        base.CHAPTERS.extend(anchor.NEW)
        for m in anchor.NEW:
            base.build(m,cache,fd,False)
        base.ROOT=row.HERE
        base.CHAPTERS.extend(row.NEW)
        for m in row.NEW:
            base.build(m,cache,fd,False)
        base.ROOT=prior.HERE
        base.CHAPTERS.extend(prior.NEW)
        for m in prior.NEW:
            base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','PolarCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'polar-audit.json').read_bytes()
    finally:
        os.close(fd)

REQUIRES = {
    'turn': "w base xx rr cc md cr",
    'tangent_unique': "w nc cc st ej jet",
    'speed': "w cc md ar cr jet",
    'half': "w rx",
    'diagonal': "w rp",
    'columns': "w ax scale",
    'factor_iff': "w ar",
    'cube_single': "w h g",
    'volume_iff': "w rp pj bd rd",
    'jacobian': "w cc md rr cr mj",
    'product': "w xy ax by' ab",
    'rate_iff': "w ss si jc nz cs tc aa ap qb",
    'drift': "w cr rc nr nc rt sa xt sy yc",
    'remainder': "w pc cc ib mb yc",
    'doubling': "w ss sy zg",
    'closing': "w",
    'reciprocal_bound': "w py",
    'excess': "w two pr pd rd ar aa pa qr hh",
    'approach': "w pb",
    'limit': "w",
    'contrast_scale': "w pin read diag pd",
    'contrast_square_inverse': "w cc td cv",
    'contrast_amplitude': "w diag xo oo pos pp vp",
    'contrast_origin': "w diag pc cc td",
    'contrast_value': "w pin single diag xo oo pos pp pv vv vp",
    'contrast_at': "w pin k' l' read diag pd pc cc",
    'contrast_domain': "w diag pc cc td",
    'contrast_laws': "w pin k' l'",
    'contrast_node': "h",
    'radial': "w base contrast",
    'ball': "w laws partner",
    'connection_total': "w pin base pd",
    'connection_domain': "w base h",
    'connection_probe': "w h",
    'connection_adjoint': "w ua ub",
    'connection_midpoint': "w base h ua ub dp",
    'connection_formula': "w base h ua ub dp nn",
    'connection_unique': "w pin h g",
    'connection_part_unique': "w h g",
    'connection_part_skew': "w h pq",
    'connection_skew': "w h pq",
    'connection_log_total': "w base pd",
    'connection_log_axis': "w lq",
    'connection_log_read': "w base lq ua",
    'connection_log': "w pin lq",
    'connection_change_total': "w lq",
    'connection_change': "w lq lk kq change metric sg",
    'connection_part_total': "w ra",
    'connection_part_add': "w h g ab pq",
    'connection_part_difference': "w ab at'",
    'connection_change_axis': "w lq change",
    'connection_curvature_total': "w base pd",
    'connection_exterior': "w curv gu gj ac bd",
    'connection_omega_total': "w base pd hi",
    'connection_curvature': "w curv omega iy",
    'connection_curvature_unique': "w pin base pd h g",
    'connection_laws': "w pin",
    'connection_return': "h",
    'connection_model': "",
    'phase_multiply': "w ap bq ab pq",
    'phase_edge': "w pin pos edge",
    'phase_word': "w pin path diag h",
    'phase_cycle': "w pin path diag",
    'phase_domain': "w pin path diag",
    'phase_diagonal': "w domain",
    'phase_transform': "w pin path domain law move",
    'phase_triple': "w pin diag",
    'phase_laws': "w pin",
    'phase_return': "h",
    'angular_imaginary': "w hi zy",
    'angular_split': "w hi rx",
    'angular_double': "w hi xy sum sv st it vh",
    'angular_trace': "w ae zy",
    'angular_tangent': "w hi",
    'angular_exist': "w hi su sv st",
    'angular_same': "w pin hi ha hb",
    'angular_scale': "w ha sr ra ru rv rt",
    'angular_add': "w ha hb ab ux vy tz",
    'angular_scale_iff': "w pin hi ha hb sr",
    'angular_add_iff': "w pin hi ha hb hc",
    'angular_laws': "w pin",
    'transport': "w pin hi sr",
    'dilation': "w pin hi sr",
    'geometry': "s pin",
    'response': "h",
    'closure': "",
    'model': "",
}
DEFS = ['Polar'+s for s in (
    'Tangent Slope Factor Volume Product Rate Limit ContrastValue ContrastAt ContrastLaws '
    'Radial BallRates ConnectionJet Connection ConnectionPart ConnectionLog '
    'ConnectionChange ConnectionCurvature ConnectionOmega ConnectionLaws PhaseEdge Phase '
    'PhaseLaws AngularTangent AngularAt AngularLaws Transport Dilation Geometry'
).split()]
MATCHES = ['polar_phase_transform.match_1']
DIRECT = ['phase_return','contrast_node','connection_return','response']
USES = {
    'factor_iff':'polar_diagonal polar_columns hp_volume_exact',
    'dilation':'polar_transport polar_angular_scale_iff polar_angular_exist polar_factor_iff',
    'speed':'contact_path ag_distrib am_cancel',
    'jacobian':'polar_volume_iff polar_factor_iff hs_cube_product polar_half',
    'drift':'polar_product polar_rate_iff polar_half ap_divide',
    'limit':'polar_reciprocal_bound polar_excess polar_approach shell_ball_range shell_squeeze',
    'ball':'polar_radial polar_limit partner_density polar_drift polar_jacobian',
    'contrast_node':'polar_contrast_at polar_contrast_scale polar_contrast_value polar_contrast_domain',
    'phase_return':'polar_phase_transform polar_phase_cycle polar_phase_domain polar_phase_triple',
    'connection_return':'polar_connection_skew polar_connection_curvature polar_connection_log '
                        'polar_connection_exterior polar_connection_formula polar_connection_change',
    'radial':'polar_turn polar_speed polar_jacobian polar_remainder polar_doubling polar_drift polar_tangent_unique',
    'response':'polar_geometry polar_dilation polar_ball polar_closing polar_angular_laws '
               'polar_contrast_laws polar_phase_laws polar_connection_laws packet_geometry',
    'closure':'polar_response hs_exact_criterion hs_member_rule',
    'model':'polar_closure hs_member_read hs_direct_datum'}


def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('polar/')}
    wanted={ns+'polar_'+name for name in REQUIRES}
    expected=wanted|{ns+k for k in DEFS}
    require(changed==expected and not changed & old.keys(),'module scope')
    helpers={ns+k for k in MATCHES}
    require(len(rows)==len(data) and data.keys()==old.keys()|expected|helpers,'missing or extra declarations')
    require(len(args)==len(binders) and binders.keys()==earlier.keys()|wanted,'wrong statements')
    for n,r in old.items():
        require(data[n]==r,'changed earlier declaration '+n)
    for n,a in earlier.items():
        require(binders[n]==a,'changed earlier argument '+n)
    def dependency_set(root):
        queue=[root]
        seen=set()
        while queue:
            n=queue.pop()
            if n in seen:continue
            require(n in data,'missing dependency '+n)
            seen.add(n)
            queue.extend(data[n][3])
        return seen
    listing=[['name','kind','module','line','proof_inputs','local_dependencies']]
    for n in sorted(changed|helpers):
        if n in helpers:
            owner=n.rsplit('.',1)[0]
            require({r[0] for r in rows if n in r[3]}=={owner},'wrong match owner '+n)
            m,line,_=loc[owner]
            kind='definition'
        else:
            m,line,kind=loc[n]
        _,k,sig,deps,types=data[n]
        require(k==kind and set(types)<=set(deps)<=data.keys(),'bad declaration '+n)
        conditions=[]
        if n in wanted:
            key=n[len(ns+'polar_'):]
            proof_args=[(v,h) for v,p,h,_ in binders[n][1] if p]
            require([v for v,h in proof_args]==REQUIRES[key].split(),'wrong assumptions '+n+repr(proof_args))
            if key in DIRECT:
                require(proof_args==[('h','Concise.ContactInput.datum')],'changed datum')
            conditions=[v+'='+h for v,h in proof_args]
        else:
            require(kind=='definition' and not binders.keys() & dependency_set(n),
                    'definition depends on recovery')
        listing.append([n[len(ns):],k,m+'.lean',line,c.show(conditions),c.show(d[len(ns):] for d in deps if d in changed|helpers)])
    require([label for label,*_ in groups]==GROUPS,'missing profile')
    for label,total,num,extra in groups:
        seen=dependency_set(ns+'polar_'+label)
        require(len(seen)==total and len(binders.keys()&seen)==num and 0<=extra<=generated,
                'wrong dependency count '+label)
        short={n.split('.')[-1] for n in seen}
        require(set(USES[label].split())<=short,'missing dependency '+label+
                ' '+repr(set(USES[label].split())-short))
        if label!='model':
            require(not {'hs_direct_datum','hs_response_exists','shear_exists','Fld'} & short,
                    'model dependence '+label)
        if label in ('factor_iff','dilation','speed','jacobian','drift','limit'):
            require(not short&{'polar_geometry','polar_closure','polar_model','shear_selection'},
                    'circular polar dependency')
        if label in DIRECT:
            require({'hs_exact_criterion','hs_member_rule'}<=short,'missing datum supplier or readback')
    # The angular and radial change of variable are measured before the
    # exponent is identified. Neither definition may prescribe a cube.
    for k in ('PolarVolume','PolarFactor','PolarDilation','PolarSlope','PolarTangent'):
        short={n.split('.')[-1] for n in dependency_set(ns+k)}
        require(not short&{'hs_cube','ac_compact','ac_partner','PolarGeometry','PolarRadial'},
                'definition prescribes the answer '+k)
    return data,binders,table(listing)

# Internal comparisons preserve each original claim's separate status.
ITEMS = {
    '14':('internal','contrast_at'),
    '15':('internal','contrast_at,contrast_node'),
    '16':('internal','contrast_scale,contrast_at,contrast_node'),
    '17':('definition','turn,tangent_unique,speed'),
    '18':('definition','angular_laws,transport,dilation,volume_iff'),
    '19':('internal','angular_laws,dilation,factor_iff,speed,jacobian,radial'),
    '20':('internal','turn,dilation,jacobian,radial'),
    '21':('internal','product,rate_iff,drift,radial'),
    '22':('partial','remainder,doubling,closing,excess,approach,limit,ball'),
    '33':('internal','contrast_at,contrast_value,contrast_node'),
    '34':('internal','contrast_scale,contrast_at,speed,radial'),
    '49':('definition','connection_total,connection_domain'),
    '50':('definition','connection_total,connection_probe,connection_midpoint'),
    '51':('internal','connection_formula,connection_unique,connection_skew,connection_return'),
    '52':('internal','connection_change,connection_exterior,connection_curvature,connection_return'),
    '54':('definition','phase_word,phase_domain'),
    '55':('internal','phase_cycle,phase_domain,phase_transform,phase_triple,phase_return'),
    '276':('definition','contrast_at'),
    '424':('repetition','contrast_at'),
    '427':('repetition','angular_laws,dilation,factor_iff,speed,jacobian,radial'),
    '449':('repetition','connection_total,connection_probe,connection_midpoint'),
    '450':('repetition','connection_change,connection_exterior,connection_curvature,connection_return'),
    '501':('repetition','contrast_at'),
    '502':('repetition','contrast_at,contrast_node'),
    '503':('repetition','angular_laws,dilation,factor_iff,speed,jacobian,radial'),
    '504':('repetition','product,rate_iff,drift,radial'),
    '512':('repetition','connection_total,connection_probe,connection_midpoint'),
    '513':('repetition','connection_change,connection_exterior,connection_curvature,connection_return,connection_formula'),
    '515':('repetition','phase_cycle,phase_domain,phase_transform,phase_triple,phase_return'),
    '592':('repetition','angular_laws,dilation,factor_iff,speed,jacobian,radial'),
    '613':('repetition','connection_change,connection_exterior,connection_curvature,connection_return,phase_return'),
    '662':('repetition','turn,dilation,jacobian,radial'),
    '667':('repetition','phase_cycle,phase_domain,phase_transform,phase_triple,phase_return'),
}


def compare_claims(ns,binders):
    old,stats=prior.compare_claims(ns,binders)
    require(old==(prior.OUT/'claims.tsv').read_bytes(),'earlier comparison changed')
    with MAP.open() as f:
        links=list(csv.DictReader(f,delimiter='\t'))
    mapping={r['key']:r for r in links}
    require(len(links)==len(mapping) and mapping.keys()==ITEMS.keys(),'changed polar scope')
    for key,row in mapping.items():
        kind,keys=ITEMS[key]
        names=['polar_'+k for k in keys.split(',')]
        require(row['comparison']==kind and row['theorems'].split(',')==names and
                row['boundary'] and row['internal_result'],'incomplete polar comparison '+key)
        for n in names:
            require(ns+n in binders,'missing mapped theorem '+n)
    src=list(csv.DictReader(io.StringIO(old.decode()),delimiter='\t'))
    rows=[list(src[0])[:-2]+['polar','internal_comparison','exact_source_status']]
    new={}
    for entry in src:
        k=entry['key']
        kind='-'
        if k in mapping:
            kind=mapping[k]['comparison']
            require(entry['id'].startswith('CDI:'),'wrong manuscript item')
            if entry['category']=='assertion' and entry['internal_comparison']=='unmapped':
                new[k]=kind
            entry['internal_comparison']='mapped'
        rows.append(list(entry.values())[:-2]+[kind,entry['internal_comparison'],entry['exact_source_status']])
    require(set(new)=={'16','19','20','21','22','33','34','51','52','55'} and
            new['22']=='partial' and list(new.values()).count('internal')==9,'wrong historical status')
    count=Counter(r['internal_comparison'] for r in src if r['category']=='assertion')
    require(count=={'mapped':stats['mapped']+len(new),'unmapped':stats['unmapped']-len(new)},
            'wrong coverage')
    return table(rows),dict(count,named_assertions=stats['named_assertions'],new_items=new)


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='8a90f7738b4509ab758ab394bc854bbd31580a5ad45c2ce3c5c44855ead0c791',
            'unexpected packet checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('polar/')}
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
    require(all(second.get(n)==entry for n,entry in basebook[7][0]),'lost a contact application')
    out['direct.tsv']=anchor.applied_inputs(book,binders,data,calls,replay.NS)
    applied=dict(book[2])
    for key in DIRECT:
        n=replay.NS+'polar_'+key
        require(n in applied and len(applied[n][0])==len(binders[n][1]),'partial result '+n)
    out['inventory.tsv']=listing
    out['claims.tsv'],scope=compare_claims(replay.NS,binders)
    sources=[HERE/(m+'.lean') for m in NEW]+[MAP,Path(__file__).resolve()]
    totals=dict(packet_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale polar '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified signed polar proofs with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

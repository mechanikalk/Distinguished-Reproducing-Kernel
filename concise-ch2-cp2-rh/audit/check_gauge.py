"""Replay the complete register with the signed gauge proofs."""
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
import check_packet as packet
import check_polar as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'gauge'
OUT = ROOT/'verification'/'gauge'
NEW = ['RHGauge'+k for k in ('Hom HomAction HomReturn Moment MomentRead MomentTrace MomentLinear '
    'MomentAffine MomentCentral MomentRadial MomentLaws HamiltonJet HamiltonSplit HamiltonSkew '
    'HamiltonIdentity HamiltonBall Hamilton Step Drop Transfer Horizontal Metric Lift Jet Rate Laws Closure').split()]
GROUPS = ('hom_return moment_linear moment_node hamilton_identity hamilton_ball hamilton_return '
          'hamilton_model step_total transfer metric curvature lift rate change return geometry '
          'response closure model').split()
MAP = ROOT/'scope'/'gauge.tsv'


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected gauge module')
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+prior.NEW)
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
                loc[ident]=('gauge/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+[NEW[-1]]


def make_driver(base,leaves):
    return prior.make_driver(base,leaves).replace('"polar-', '"gauge-')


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
        (base.BUILD/'gauge-roots').write_text('\n'.join(roots))
        (base.BUILD/'gauge-groups').write_text('\n'.join(
            label+' '+replay.NS+'gauge_'+label for label in GROUPS))
        (base.BUILD/'GaugeCheck.lean').write_text(driver)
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
        base.ROOT=packet.HERE
        base.CHAPTERS.extend(packet.NEW)
        for m in packet.NEW:
            base.build(m,cache,fd,False)
        base.ROOT=prior.HERE
        base.CHAPTERS.extend(prior.NEW)
        for m in prior.NEW:
            base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','GaugeCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'gauge-audit.json').read_bytes()
    finally:
        os.close(fd)


REQUIRES = {
  "hom_complement": "w",
  "hom_response": "w",
  "hom_jet": "w",
  "hom_graph": "w eq",
  "hom_at": "w linear hu",
  "hom_equal": "w",
  "hom_chart": "w rb",
  "hom_sum": "w",
  "hom_scale": "w",
  "hom_metric": "w",
  "hom_line": "w law all hit ra au",
  "hom_plane": "w law all hit xy xv",
  "hom_transport": "w k l law all fixed h g hu gv",
  "hom_action": "w k l law all fixed h",
  "hom_stabilizer": "w k l",
  "hom_basis": "w",
  "hom_laws": "w k l",
  "hom_return": "h",
  "moment_at": "w sk uv uu vu",
  "moment_real": "w hi sk read",
  "moment_unique": "w pin sk one two",
  "moment_exists": "w pin hi sk uv rv uu nd",
  "moment_scale": "w all out sk ru uv wz sc",
  "moment_dyad": "w all out sk uv uu nd",
  "moment_trace": "w pin hi all out sk uu nd",
  "moment_rows": "w all out sk ru uv wz uw uw'",
  "moment_add": "w all out sk ru rw uv wz ef uw uw'",
  "moment_jet": "w all out sk av aw rj xu az",
  "moment_linear": "w all out sk",
  "moment_lift": "w all",
  "moment_signed_zero": "w ap bq ab",
  "moment_lift_skew": "w sk",
  "moment_affine": "w sk xy xx yx na",
  "moment_scalar_skew": "w jk neg",
  "moment_center": "w pin hi",
  "moment_center_skew": "w hi cen",
  "moment_central": "w hi cen diag xx",
  "moment_reading": "w pin diag nd xx md",
  "moment_radial": "w pin diag read law",
  "moment_laws": "w pin k' l'",
  "moment_node": "h",
  "hamilton_field": "w rv",
  "hamilton_build": "w hi base pd av aw rw field",
  "hamilton_moment": "w jet",
  "hamilton_total": "w hi base pd all out",
  "hamilton_probe": "w base lq gu sg sj uj db qh",
  "hamilton_leading": "w base pd field vs rd' lq",
  "hamilton_split": "w base pd field vs rd' sj vj gu sg db rh",
  "hamilton_skew": "w sk av base pd vs rd' rs",
  "hamilton_reverse": "w sk av aw base pd vs rd' ws vj hk yz rh rk yp",
  "hamilton_cancel": "w yp bz bc pq tn",
  "hamilton_identity": "w sk jet omega",
  "hamilton_ball_iff": "w sk jet omega",
  "hamilton_boost": "w",
  "hamilton_origin": "w",
  "hamilton_ball": "w hi",
  "hamilton_laws": "w",
  "hamilton_return": "h",
  "hamilton_model": "",
  "step_total": "w law full lift",
  "step_unique": "w law full lift one two",
  "components": "w h",
  "projection": "w xx pd drop",
  "push": "w law full hit step drop",
  "collect": "w lj lq qy ab jy ky jv dg jb",
  "pull": "w lj lq base vert tan bc bc' drop",
  "transfer": "w law full lift step xx nd lj src dst",
  "log": "w law full lift step xx pd yy pb lj",
  "shift": "w pin law full lift step xx pd yy pb lj part xα yα",
  "horizontal": "w base pd drop gu rs ds",
  "cross": "w law move jh perp step norm hv hu",
  "metric": "w law full lift step other xx pd yy pg src dst ri st",
  "curvature": "w pin law full lift step other xx pd yy pg src dst",
  "unit_total": "w pin xx pd",
  "coordinate": "w na rp ap jb by' ah jy",
  "lift": "w law full lift phase src dst move",
  "phase_tangent": "w unit tp",
  "split": "w part",
  "join": "w real skew mt",
  "rate": "w phase nj lj",
  "rate_total": "w pin lift step phase",
  "change": "w pin law full lift step xx pd yy pb phase rate src dst",
  "laws": "w pin",
  "return": "h",
  "geometry": "s pin",
  "response": "h",
  "closure": "",
  "model": ""
}
DEFS=["Gauge"+s for s in (
    "Hom HomJet HomMove HomLaws Skew Moment MomentLinear MomentPlaneSkew MomentLift "
    "MomentCenter MomentReading MomentRadial MomentLaws HamiltonField HamiltonJet "
    "HamiltonBoost HamiltonLaws Step Unit UnitJet PhaseJet PhaseRate Laws "
    "Geometry").split()]
MATCHES=[]
DIRECT = ["hom_return","moment_node","hamilton_return","return","response"]
USES = {
    'hom_return':'gauge_hom_laws gauge_hom_jet gauge_hom_stabilizer gauge_hom_basis gauge_hom_metric',
    'moment_linear':'gauge_moment_rows gauge_moment_scale gauge_moment_add gauge_moment_jet',
    'moment_node':'gauge_moment_trace gauge_moment_central gauge_moment_affine gauge_moment_radial '
                  'polar_contrast_laws gauge_moment_unique',
    'hamilton_identity':'gauge_hamilton_split gauge_hamilton_reverse gauge_hamilton_cancel',
    'hamilton_ball':'gauge_hamilton_boost gauge_hamilton_origin gauge_hamilton_identity',
    'hamilton_return':'gauge_hamilton_laws gauge_hamilton_total gauge_hamilton_moment gauge_hamilton_ball',
    'hamilton_model':'hs_response_exists gauge_hamilton_return',
    'step_total':'divide_vector chart_factor_axis lift_image_axis',
    'transfer':'gauge_push gauge_pull hs_drop_unique hs_preserving_rigid',
    'metric':'gauge_transfer gauge_horizontal gauge_cross lift_diagonal',
    'curvature':'gauge_metric polar_connection_exterior tangent_total',
    'lift':'diagonal_covariance diagonal_unique chart_entry gauge_coordinate hs_preserving_rigid',
    'rate':'gauge_split gauge_join gauge_phase_tangent polar_connection_part_skew real_multiple_iff',
    'change':'gauge_transfer gauge_rate gauge_shift polar_connection_log',
    'return':'gauge_laws gauge_change gauge_step_unique gauge_curvature gauge_lift gauge_rate_total '
             'endpoint_phase gram_unit_representative gauge_step_total',
    'geometry':'hs_exact_equations packet_geometry signed_orbit chart_compact chart_partner '
               'polar_angular_laws polar_connection_laws gauge_laws gauge_hom_laws gauge_moment_laws '
               'gauge_moment_linear gauge_hamilton_laws',
    'response':'gauge_geometry hs_exact_criterion hs_member_rule',
    'closure':'gauge_response hs_exact_criterion hs_member_rule',
    'model':'gauge_closure hs_member_read hs_direct_datum'}


def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('gauge/')}
    wanted={ns+'gauge_'+name for name in REQUIRES}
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
            key=n[len(ns+'gauge_'):]
            proof_args=[(v,h) for v,p,h,_ in binders[n][1] if p]
            require([v for v,h in proof_args]==REQUIRES[key].split(),'wrong assumptions '+n+repr(proof_args))
            if key in DIRECT:
                require(proof_args==[('h','Concise.ContactInput.datum')],'changed datum')
            conditions=[v+'='+h for v,h in proof_args]
        else:
            require(kind=='definition' and not binders.keys() & dependency_set(n),
                    'definition depends on recovery')
        listing.append([n[len(ns):],k,m+'.lean',line,c.show(conditions),c.show(d[len(ns):] for d in deps if d in changed|helpers)])
    # The first-order equations must be independent of the claimed
    # transformation laws, signed contraction and measured readouts.
    for k in ('GaugeStep','GaugeUnit','GaugePhaseRate','GaugeMoment','GaugeHamiltonJet','GaugeHomJet'):
        short={n.split('.')[-1] for n in dependency_set(ns+k)}
        require(not short&{'PolarConnection','PolarConnectionPart','PolarConnectionOmega',
                'PolarConnectionCurvature','CarrierTrace','GaugeGeometry','GaugeLaws','PolarGeometry',
                'GaugeHamiltonLaws','GaugeMomentLaws','GaugeHomLaws','ac_compact','ac_partner'},
                'definition prescribes the answer '+k)
    require([label for label,*_ in groups]==GROUPS,'missing profile')
    for label,total,num,extra in groups:
        seen=dependency_set(ns+'gauge_'+label)
        require(len(seen)==total and len(binders.keys()&seen)==num and 0<=extra<=generated,
                'wrong dependency count '+label)
        short={n.split('.')[-1] for n in seen}
        require(set(USES[label].split())<=short,'missing dependency '+label+
                ' '+repr(set(USES[label].split())-short))
        if label not in ('model','hamilton_model'):
            require(not {'hs_direct_datum','hs_response_exists','shear_exists','Fld'} & short,
                    'model dependence '+label)
        if label in ('rate','lift','transfer','metric','hamilton_identity','moment_linear'):
            require(not short&{'gauge_laws','gauge_geometry','gauge_response','gauge_closure'},
                    'circular gauge dependency')
        if label in DIRECT:
            require({'hs_exact_criterion','hs_member_rule'}<=short,'missing datum supplier or readback')
    return data,binders,table(listing)

# Internal comparisons preserve each original claim's separate status.
ITEMS = {
    '4':('internal','hom_jet,hom_chart,hom_sum,hom_scale,hom_metric,hom_basis,hom_stabilizer,hom_return'),
    '53':('internal','step_total,step_unique,lift,rate,rate_total,change,metric,curvature,return'),
    '92':('definition','moment_linear,moment_real,moment_trace,moment_node'),
    '93':('correction','hamilton_total,hamilton_identity,hamilton_ball_iff,hamilton_ball,hamilton_return,hamilton_model'),
    '96':('internal','moment_lift_skew,moment_affine,moment_center_skew,moment_central,moment_node'),
    '97':('internal','moment_reading,moment_radial,moment_node'),
    '455':('repetition','moment_trace,moment_node'),
    '456':('repetition','moment_affine'),
    '457':('repetition','moment_center,moment_center_skew'),
    '458':('repetition','moment_central,moment_radial'),
    '520':('repetition','moment_linear,moment_trace'),
    '521':('correction','hamilton_identity,hamilton_ball'),
    '522':('repetition','moment_affine,moment_central,moment_radial'),
}


def compare_claims(ns,binders):
    old,stats=prior.compare_claims(ns,binders)
    require(old==(prior.OUT/'claims.tsv').read_bytes(),'earlier comparison changed')
    with MAP.open() as f:
        links=list(csv.DictReader(f,delimiter='\t'))
    mapping={r['key']:r for r in links}
    require(len(links)==len(mapping) and mapping.keys()==ITEMS.keys(),'changed gauge scope')
    for key,row in mapping.items():
        kind,keys=ITEMS[key]
        names=['gauge_'+k for k in keys.split(',')]
        require(row['comparison']==kind and row['theorems'].split(',')==names and
                row['boundary'] and row['internal_result'],'incomplete gauge comparison '+key)
        for n in names:
            require(ns+n in binders,'missing mapped theorem '+n)
    src=list(csv.DictReader(io.StringIO(old.decode()),delimiter='\t'))
    rows=[list(src[0])[:-2]+['gauge','internal_comparison','exact_source_status']]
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
    require(set(new)=={'4','53','93','96','97'} and
            new['93']=='correction' and list(new.values()).count('internal')==4,'wrong historical status')
    count=Counter(r['internal_comparison'] for r in src if r['category']=='assertion')
    require(count=={'mapped':stats['mapped']+len(new),'unmapped':stats['unmapped']-len(new)},
            'wrong coverage')
    return table(rows),dict(count,named_assertions=stats['named_assertions'],new_items=new)


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='e427b4fac4880b69214131575b43c85f68173662afc4c910a48166b8127b3105',
            'unexpected polar checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('gauge/')}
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
        n=replay.NS+'gauge_'+key
        require(n in applied and len(applied[n][0])==len(binders[n][1]),'partial result '+n)
    out['inventory.tsv']=listing
    out['claims.tsv'],scope=compare_claims(replay.NS,binders)
    sources=[HERE/(m+'.lean') for m in NEW]+[MAP,Path(__file__).resolve()]
    totals=dict(polar_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale gauge '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified signed gauge proofs with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

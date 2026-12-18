"""Replay the complete register with the point-only input and arithmetic proofs."""
from pathlib import Path
import argparse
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
import check_recovery as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'incidence'
OUT = ROOT/'verification'/'incidence'
NEW = ['RHIncidence'+k for k in ('Path Tests Operations Level Cubic Pin Coverage Axis Match Blank Criterion '
    'Value Sum Opposite Datum Equation Closure').split()]
GROUPS = 'pin cover pair axis extend match reflect criterion restore value mul sum level datum equation repeat select exists'.split()


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected incidence module')
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+prior.NEW)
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
                loc[ident]=('incidence/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+[NEW[-1]]


def make_driver(base,leaves):
    driver=prior.make_driver(base,leaves).replace('"recovery-', '"incidence-')
    mark='open Elab Command in\nrun_cmd do\n  let src ← getEnv'
    place='let (checked, generated) ← replay input'
    require(driver.count(mark)==1 and driver.count(place)==1,'changed replay driver')
    driver=driver.replace(mark,(ROOT/'audit'/'PointSyntax.lean.inc').read_text()+'\n'+mark)
    return driver.replace(place,place+'\n  PointSyntax.check checked')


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
        (base.BUILD/'incidence-roots').write_text('\n'.join(roots))
        (base.BUILD/'incidence-groups').write_text('\n'.join(
            label+' '+replay.NS+'incidence_'+label for label in GROUPS))
        (base.BUILD/'IncidenceCheck.lean').write_text(driver)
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
        for layer in (anchor,row,packet,polar,gauge,prior):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','IncidenceCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'incidence-audit.json').read_bytes()
    finally:
        os.close(fd)

DEFS = ('SharedContact ContactPath PathReturn PathAxis PathMatch PathTurn PathValue PathMul '
        'PathSum PathOpposite PathLevel PathCubic PathCompact PathPartner').split()
REQUIRES = {
    'return':'', 'along':'h', 'roots':'axis', 'axis':'s loop',
    'blank':'loop axis total ej', 'middle':'sym loop axis other zero step',
    'reflect':'sym loop ff axis other total ej fx xu zu',
    'repeat':'s', 'select':'h', 'exists':'', 'cover':'w', 'identity':'w',
    'pair':'sym cover p ea eb', 'all':'s loop ii', 'criterion':'', 'restore':'h',
    'mark':'', 'datum':'', 'cubic':'w', 'compact':'w', 'partner':'w', 'equation':'s',
    'reach':'axis ex', 'routes':'loop axis', 'extend':'sym loop axis ea',
    'compare':'all extend', 'match':'sym loop axis', 'turn':'sym loop axis',
    'opposite':'w', 'level':'w', 'names':'', 'pin':'sym p ek ka xi h',
    'unique':'sym p ea xi path', 'share':'p ea xu together', 'lift':'p ea xu route',
    'corner':'w live eg ge sum', 'dual':'w ea eb', 'sum':'w',
    'image':'w ea', 'read':'w', 'value':'w', 'cell':'w h', 'mul':'w'
}
USES = {
    'pin':'ge_touch SharedContact',
    'cover':'rsl_orbit self_dichotomy',
    'pair':'incidence_lift incidence_unique',
    'axis':'incidence_identity incidence_pair recovery_axis',
    'extend':'incidence_pair incidence_routes incidence_reach',
    'match':'incidence_extend incidence_compare',
    'reflect':'incidence_middle incidence_blank incidence_reach',
    'criterion':'incidence_reflect incidence_turn incidence_axis cancel_criterion',
    'restore':'incidence_criterion recovery_motion',
    'value':'incidence_read matches_value',
    'mul':'incidence_image am_of',
    'sum':'incidence_dual incidence_corner incidence_cell ap_add',
    'level':'incidence_opposite incidence_sum',
    'datum':'incidence_mark incidence_level incidence_criterion hs_exact_criterion',
    'equation':'incidence_compact incidence_partner incidence_sum incidence_mul',
    'repeat':'hs_both_inputs incidence_equation',
    'select':'incidence_repeat incidence_mark hs_member_rule',
    'exists':'hs_direct_datum incidence_select incidence_datum'
}
MATCHES = {'incidence_along.match_1': ('incidence_along', 'incidence_roots')}

def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('incidence/')}
    wanted={ns+'incidence_'+name for name in REQUIRES}
    require(changed==wanted|{ns+k for k in DEFS} and not changed & old.keys(),'module scope')
    helpers={ns+k for k in MATCHES}
    require(len(rows)==len(data) and data.keys()==old.keys()|changed|helpers,'missing or extra declaration')
    require(len(args)==len(binders) and binders.keys()==earlier.keys()|wanted,'wrong statements')
    for n,r in old.items():
        require(data[n]==r,'changed earlier declaration '+n)
    for n,a in earlier.items():
        require(binders[n]==a,'changed earlier argument '+n)
    plain={ns+k for k in DEFS+['LocalStep','LocalAnchor']} | {'Contact.A','Contact.Agree','Contact.Row'}
    logical={'And','Or','Not','Exists','Iff','False','Eq'}
    for n in sorted(plain):
        require(data[n][1]=='definition' and set(data[n][3])<=plain|logical,
                'nonlocal symbol in point formula '+n+' '+repr(set(data[n][3])-plain-logical))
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
            key=n[len(ns+'incidence_'):]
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
        todo=[ns+'incidence_'+label]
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
        if label in ('extend','match','reflect'):
            require(not {'rax_solution','rw_marked','hs_perp_motion','datum'} & short,
                    'early comparison assumes geometry '+label)
    return data,binders,table(listing)


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='26da54b63f186bf5c78c09201ccb5fc43d84869c01dd2345f21ba3a05ef142e7',
            'unexpected recovery checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('incidence/')}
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
    out['inventory.tsv']=listing
    out['claims.tsv'],scope=gauge.compare_claims(replay.NS,binders)
    scope=dict(scope,new_items={})
    sources=[HERE/(m+'.lean') for m in NEW]+[ROOT/'audit'/'PointSyntax.lean.inc',Path(__file__).resolve()]
    totals=dict(recovery_sha256=digest(stored),kernel_sha256=digest(raw),
        files={str(p.relative_to(ROOT)):digest(p.read_bytes()) for p in sources},
        modules=NEW,extra_definitions=len(DEFS),generated_match_helpers=len(MATCHES),extra_theorems=len(REQUIRES),
        point_formulas=DEFS+['LocalAnchor','LocalStep','Contact.A','Contact.Agree','Contact.Row'],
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
        require((OUT/name).read_bytes()==value,'stale incidence '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified point comparison proofs with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

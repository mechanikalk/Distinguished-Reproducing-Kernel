"""Replay the complete register including return to the unit and forward contact proofs."""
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
import check_recovery as recovery
import check_incidence as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'inward'
OUT = ROOT/'verification'/'inward'
NEW = ['RHInward'+k for k in ('Tests Paths Fix Inverse Every Motion Blank Reflect Criterion '
    'Direction Hub Four Datum Closure').split()]
GROUPS = 'fixed inverse every axis complete motion point access reflect off solve criterion datum fold four select exists'.split()


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected inward module')
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+prior.NEW)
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
                loc[ident]=('inward/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+[NEW[-1]]


def make_driver(base,leaves):
    # Preserve the preceding syntax audit. Give the new inputs a second,
    # stricter pass with PathAxis and PathReturn removed from the grammar.
    driver=prior.make_driver(base,leaves).replace('"incidence-', '"inward-')
    scan=(ROOT/'audit'/'PointSyntax.lean.inc').read_text()
    require(driver.count(scan)==1 and driver.count('PointSyntax.check checked')==1,
            'changed prior syntax check')
    more=scan.replace('PointSyntax','UnitSyntax').replace('incidence_', 'inward_')
    source='`PathReturn, `PathAxis'
    require(more.count(source)==1,'missing prior comparison atoms')
    more=more.replace(source,'`SendsContacts, `ReachesUnit')
    more=more.replace('defs ++ [`Contact.Match]', 'defs ++ [`Contact.Match, ns ++ `PathAxis, ns ++ `Transmits]')
    more=more.replace('if k == `Contact.Match then','if !(defs.contains k) then')
    more=more.replace('accepted a quantifier over transformations','accepted a forbidden comparison')
    more=more.replace('Rejected unrestricted motion quantification in original comparison',
                      'Rejected the older motion, axis and transmission tests as input formulas')
    return driver.replace(scan,scan+'\n'+more).replace('PointSyntax.check checked',
        'PointSyntax.check checked\n  UnitSyntax.check checked')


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
        (base.BUILD/'inward-roots').write_text('\n'.join(roots))
        (base.BUILD/'inward-groups').write_text('\n'.join(
            label+' '+replay.NS+'inward_'+label for label in GROUPS))
        (base.BUILD/'InwardCheck.lean').write_text(driver)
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
        for layer in (anchor,row,packet,polar,gauge,recovery,prior):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','InwardCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'inward-audit.json').read_bytes()
    finally:
        os.close(fd)

DEFS = ['SendsContacts','ReachesUnit','Transmits']
POINT = [k for k in prior.DEFS if k not in ('PathReturn','PathAxis')]+DEFS[:2]+['LocalAnchor','LocalStep']
REQUIRES = {
    'name':'xu uv', 'blank':'xu zx', 'send':'h', 'chain':'p q',
    'across':'sym p ea same xu et\' xt', 'fixed':'sym cover p ea same xu', 'both':'sym loop cover p ee',
    'inverse':'sym loop p q ue ei ij je', 'return':'sym loop axis p ue',
    'every':'sym loop axis', 'reverse':'sym r xu uy', 'axis':'sym loop',
    'align':'sym loop axis h ea xy', 'graph':'sym loop axis h ea', 'complete':'sym loop reach h ea eb',
    'visible':'w point a a a a', 'point':'sym zero detect', 'access':'sym loop axis zero ff detect a a',
    'middle':'sym loop ff axis detect zero step', 'reflect':'sym loop ff axis detect total ej fx xu zu',
    'off':'sym loop ff axis detect total ej', 'zero':'axis off keep z',
    'motion':'sym loop reach off left right first second send',
    'solve':'h','criterion':'','tests':'','hub':'all split','hub_tests':'sym loop all split',
    'four':'','mark':'','datum':'','fold':'s','select':'h','exists':''
}
USES = {
    'fixed':'inward_across ge_touch',
    'inverse':'inward_both inward_chain inward_name',
    'every':'inward_return rw_pair_congr',
    'axis':'inward_every inward_reverse incidence_pair',
    'complete':'inward_graph inward_align inward_every',
    'motion':'inward_complete inward_zero',
    'point':'self_point_iff',
    'access':'incidence_match ge_saturate',
    'reflect':'inward_middle inward_access incidence_blank',
    'off':'inward_middle incidence_blank',
    'solve':'inward_point inward_reflect inward_axis cancel_criterion',
    'criterion':'inward_solve inward_visible incidence_criterion',
    'datum':'inward_mark inward_tests incidence_mark hs_exact_criterion',
    'fold':'inward_criterion inward_every inward_motion inward_off hs_member_rule hs_both_inputs',
    'four':'inward_hub inward_hub_tests inward_point',
    'select':'inward_mark inward_fold incidence_select',
    'exists':'inward_datum inward_select hs_direct_datum'
}
MATCHES = {'inward_'+n+'.match_1': ('inward_'+n,) for n in ('four','name','zero')}

def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('inward/')}
    wanted={ns+'inward_'+name for name in REQUIRES}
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
            key=n[len(ns+'inward_'):]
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
        todo=[ns+'inward_'+label]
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
        if label in ('fixed','inverse','every','axis','complete','motion','point','access','reflect','off'):
            require(not {'rax_solution','rw_marked','hs_perp_motion','datum'} & short,
                    'early comparison assumes geometry '+label)
    return data,binders,table(listing)


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='8ee8411ec5fb5bc3d2519ae04898643e96fefbabcfbb3cb82eae3de8d738afd6',
            'unexpected incidence checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('inward/')}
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
    totals=dict(incidence_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale inward '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified return proofs with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

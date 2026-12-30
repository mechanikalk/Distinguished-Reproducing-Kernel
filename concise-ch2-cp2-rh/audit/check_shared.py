"""Replay the complete register with the companion column and frame recovery proofs."""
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
import check_incidence as incidence
import check_inward as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'shared'
OUT = ROOT/'verification'/'shared'
NEW = ['RHShared'+k for k in ('Tests Partner Inverse Axis Visible Motion Criterion Datum Four Closure').split()]
GROUPS = ('pin column send inverse pair axis every access middle reflect diagonal motion solve '
          'criterion mark datum recover_frame four fold select exists').split()


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected shared module')
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+prior.NEW)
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
                loc[ident]=('shared/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+[NEW[-1]]


def make_driver(base,leaves):
    # Retain both prior grammar passes and check the new input separately.
    driver=prior.make_driver(base,leaves).replace('"inward-', '"shared-')
    scan=(ROOT/'audit'/'PointSyntax.lean.inc').read_text()
    require(driver.count(scan)==1 and driver.count('PointSyntax.check checked')==1,
            'changed prior syntax check')
    more=scan.replace('PointSyntax','SharedSyntax').replace('incidence_', 'shared_')
    source='`PathReturn, `PathAxis'
    require(more.count(source)==1,'missing prior comparison atoms')
    more=more.replace(source,'`KeepsShared, `SharedReturn')
    more=more.replace('defs ++ [`Contact.Match]', 'defs ++ [`Contact.Match, ns ++ `PathAxis, ns ++ `Transmits, ns ++ `ReachesUnit, ns ++ `SharedColumn]')
    more=more.replace('if k == `Contact.Match then','if !(defs.contains k) then')
    # The body of SendsContacts itself uses only primitive point formulas.
    # Check that the old *named* test is excluded, even though its expansion
    # can be expressed with those atoms. Paired names are never inputs.
    more=more.replace('accepted a quantifier over transformations','accepted a forbidden comparison {k}')
    more=more.replace('  for k in [`shared_criterion,', '''
  for k in [`SendsContacts, `ReachesUnit, `PathReturn, `SharedColumn] do
    let atom := mkApp4 (mkConst (ns ++ k)) carrier relation point point
    unless formula atom matches .error _ do throw s!"accepted excluded input atom {k}"
  for k in [`shared_criterion,''')
    more=more.replace('Rejected unrestricted motion quantification in original comparison',
                      'Rejected the prior paired tests and constructed column as input formulas')
    return driver.replace(scan,scan+'\n'+more).replace('PointSyntax.check checked',
        'PointSyntax.check checked\n  SharedSyntax.check checked')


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
        (base.BUILD/'shared-roots').write_text('\n'.join(roots))
        (base.BUILD/'shared-groups').write_text('\n'.join(
            label+' '+replay.NS+'shared_'+label for label in GROUPS))
        (base.BUILD/'SharedCheck.lean').write_text(driver)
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
        for layer in (anchor,row,packet,polar,gauge,recovery,incidence,prior):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','SharedCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'shared-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = ['KeepsShared','SharedReturn','SharedColumn']
POINT = [k for k in prior.POINT if k not in ('SendsContacts','ReachesUnit')]+DEFS[:2]
REQUIRES = {
    'pin':'sym hs hr us ur','column':'sym h','name':'sym ts sr','send':'sym h',
    'inverse':'sym loop p q ue ei ij je','pair':'sym loop axis p ue',
    'forget':'p','axis':'sym loop','every':'sym loop axis p',
    'access':'sym loop ff axis see a a','middle':'sym loop ff axis see total ej',
    'reflect':'sym loop ff axis see total ej fx xu zu','diagonal':'sym zero point a',
    'motion':'h','solve':'h','criterion':'','mark':'','datum':'','recover_frame':'h',
    'four':'','fold':'s','select':'h','exists':''
}
USES = {
    'pin':'ge_touch',
    'column':'shared_pin ContactPath KeepsShared',
    'send':'shared_column inward_blank',
    'inverse':'shared_name shared_send inward_both inward_chain',
    'pair':'shared_inverse',
    'axis':'shared_pair shared_forget incidence_pair',
    'every':'shared_axis inward_complete shared_send',
    'access':'incidence_extend ge_saturate',
    'middle':'shared_access incidence_blank blank_axis_zero',
    'reflect':'shared_middle incidence_extend',
    'diagonal':'spin_quiet',
    'motion':'shared_axis shared_reflect shared_diagonal cancel_recover blank_motion blank_inverse spin_blank',
    'solve':'shared_motion lift_column contact_direction_iff',
    'criterion':'shared_solve inward_criterion',
    'mark':'inward_mark shared_criterion',
    'datum':'shared_mark hs_exact_criterion',
    'recover_frame':'shared_datum recovery_datum recovery_frame',
    'four':'inward_four shared_every',
    'fold':'shared_criterion shared_every hs_member_rule hs_both_inputs',
    'select':'shared_mark shared_recover_frame shared_fold incidence_select',
    'exists':'shared_datum shared_select hs_direct_datum'
}
MATCHES = {'shared_diagonal.match_1': ('shared_diagonal',),
           'shared_every.match_1': ('shared_every',),
           'shared_every.match_2': ('shared_every',)}


def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('shared/')}
    wanted={ns+'shared_'+name for name in REQUIRES}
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
            key=n[len(ns+'shared_'):]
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
        todo=[ns+'shared_'+label]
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
        if label in ('pin','column','send','inverse','pair','axis','every','access','middle','reflect','diagonal'):
            require(not {'rax_solution','rw_marked','hs_perp_motion','datum'} & short,
                    'early comparison assumes geometry '+label)
        if label=='motion':
            require(not {'rax_solution','rw_marked','sgl_frame','datum','DirectionTests'} & short,
                    'motion depends on a downstream result')
        if label in ('pin','column','send','inverse','pair','axis','every'):
            require(not {'PathTurn','LocalStep','TestAt','LocalAnchor','DirectionTests'} & short,
                    'paired comparison depends on local geometry '+label)
    return data,binders,table(listing)



def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='562f9a3b178206810e8a44b5b0f33546015ebaa2d513fb0b0cc7483f295501c1',
            'unexpected inward checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('shared/')}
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
    totals=dict(inward_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale shared '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified frame and column proofs with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

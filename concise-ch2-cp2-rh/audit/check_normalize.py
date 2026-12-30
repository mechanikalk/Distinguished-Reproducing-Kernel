"""Replay the complete register with the unmarked normalization proofs and finite examples."""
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
import check_inward as inward
import check_shared as shared
import check_basis as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'normalize'
OUT = ROOT/'verification'/'normalize'
NEW = ['RHNormalize'+k for k in (
    'Path Rebase Direction Axis Square Criterion Dense Two Four Turn Five Sign Grid Nine Closure').split()]
GROUPS = ('second loop cover rebase target direction point fixed shared axis visible routes square necessary '
          'inputs equiv criterion mark datum two four five miss nine fold select exists').split()


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected normalize module')
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+shared.NEW+prior.NEW)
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
                loc[ident]=('normalize/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+['RHNormalize'+k for k in ('Two','Four','Five','Nine','Closure')]


def make_driver(base,leaves):
    driver=prior.make_driver(base,leaves).replace('"basis-', '"normalize-')
    scan=(ROOT/'audit'/'PointSyntax.lean.inc').read_text()
    scan=scan.replace('Checked {defs.length} point definitions, three right-hand sides and selection input',
        'Checked {defs.length} point definitions and three equivalences with selection inputs')
    require(driver.count(scan)==1 and driver.count('PointSyntax.check checked')==1,
            'changed prior syntax check')
    more=scan.replace('PointSyntax','NormalizeSyntax').replace('incidence_', 'normalize_')
    more=more.replace('`PathReturn, `PathAxis','`KeepsShared, `Normalizes')
    more=more.replace('  for k in [`normalize_criterion,', '''
  for k in [`SendsContacts, `ReachesUnit, `PathReturn, `PathAxis, `SharedReturn,
            `SharedColumn, `Transmits, `PointReturn, `TestAt, `rax_solution] do
    let atom := mkApp4 (mkConst (ns ++ k)) carrier relation point point
    unless formula atom matches .error _ do throw s!"accepted excluded input atom {k}"
  for k in [`normalize_criterion,''')
    more=more.replace('Rejected unrestricted motion quantification in original comparison',
        'Checked unmarked comparison and rejected older tests as input atoms')
    return driver.replace(scan,scan+'\n'+more).replace('PointSyntax.check checked',
        'PointSyntax.check checked\n  NormalizeSyntax.check checked')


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
        (base.BUILD/'normalize-roots').write_text('\n'.join(roots))
        (base.BUILD/'normalize-groups').write_text('\n'.join(
            label+' '+replay.NS+'normalize_'+label for label in GROUPS))
        (base.BUILD/'NormalizeCheck.lean').write_text(driver)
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
        for layer in (anchor,row,packet,polar,gauge,recovery,incidence,inward,shared,prior):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','NormalizeCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'normalize-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = ['Normalizes']
POINT = [k for k in shared.POINT if k!='SharedReturn']+DEFS
REQUIRES = {
    'pin':'sym m ei ia xu h', 'flip':'h ea', 'second':'sym p xa av xt', 'loop':'sym p loop ex xt',
    'route':'h be', 'cover':'sym p loop', 'rebase':'sym cover p ei',
    'target':'sym p kt', 'direction':'sym p kt xs', 'point':'sym p', 'fixed':'sym p',
    'shared':'sym p loop a', 'axis':'sym p loop a', 'visible':'sym p loop ff a a',
    'routes':'w cells na', 'square':'sym loop axis routes nx p xv', 'necessary':'s loop',
    'inputs':'h', 'equiv':'', 'criterion':'', 'mark':'', 'datum':'',
    'dense_path':'meet h', 'dense':'sym meet split','exclude':'meet', 'read':'sym meet kk eq',
    'two':'','four':'','turn':'sym meet split silent zero opp edge',
    'conflict':'sym meet ff pp pe pf qe qf ef qp z','five':'',
    'sign':'ia', 'miss':'', 'match':'eq', 'quarter':'', 'translate':'',
    'nine_point':'', 'adjoint':'', 'nine':'',
    'fold':'s','select':'h','exists':''
}
USES = {
    'second':'normalize_pin normalize_flip shared_send',
    'loop':'normalize_second ge_touch',
    'cover':'normalize_loop inward_fixed normalize_route',
    'rebase':'normalize_pin shared_send',
    'target':'normalize_second ge_touch',
    'direction':'normalize_target normalize_second',
    'point':'normalize_target',
    'fixed':'normalize_point cancel_fixed',
    'shared':'normalize_cover normalize_rebase normalize_loop',
    'axis':'normalize_shared shared_axis inward_axis',
    'visible':'normalize_axis incidence_reach incidence_lift',
    'routes':'af_partner self_project rsl_orbit',
    'square':'incidence_roots incidence_unique incidence_pair ge_saturate',
    'necessary':'normalize_routes normalize_square self_project rsl_orbit',
    'inputs':'normalize_point normalize_visible normalize_shared',
    'equiv':'normalize_inputs normalize_necessary shared_solve',
    'criterion':'shared_criterion normalize_equiv',
    'mark':'shared_mark normalize_equiv',
    'datum':'normalize_mark hs_exact_criterion',
    'two':'normalize_dense normalize_exclude normalize_fixed',
    'four':'shared_four normalize_dense normalize_fixed',
    'five':'normalize_turn normalize_conflict normalize_exclude normalize_fixed normalize_read normalize_dense',
    'miss':'normalize_loop normalize_rebase normalize_sign sign_square',
    'nine':'normalize_miss normalize_adjoint normalize_quarter normalize_match normalize_translate normalize_nine_point nine_turn nine_exact nine_excluded',
    'fold':'normalize_criterion normalize_direction normalize_fixed hs_member_rule hs_both_inputs',
    'select':'normalize_inputs normalize_fold shared_select basis_select shared_recover_frame',
    'exists':'normalize_select normalize_datum hs_direct_datum'
}
MATCHES = {
    'normalize_conflict.match_1':('normalize_conflict',),
    'normalize_five.match_1':('normalize_five',),
    'normalize_five.match_2':('normalize_five',),
    'normalize_four.match_1':('normalize_four',),
    'normalize_nine_point.match_1':('normalize_nine_point',),
    'normalize_point.match_1':('normalize_point',),
    'normalize_translate.match_1':('normalize_translate',),
    'normalize_translate.match_2':('normalize_translate',)
}


def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('normalize/')}
    wanted={ns+'normalize_'+name for name in REQUIRES}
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
    require(set(data[ns+'Normalizes'][3])=={'And','Exists','Contact.A',ns+'ContactPath',ns+'KeepsShared'},
            'normalization formula depends on another predicate')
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
            key=n[len(ns+'normalize_'):]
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
        todo=[ns+'normalize_'+label]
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
        if label in GROUPS[:GROUPS.index('routes')]:
            require(not {'rax_solution','rw_marked','sgl_frame','hs_perp_motion','datum',
                    'LocalStep','LocalAnchor','PathTurn','TestAt','DirectionTests','hs_member'} & short,
                    'unmarked proof depends on local geometry '+label)
        if label in ('target','direction','point','fixed','loop','second','cover','rebase','shared'):
            require(not {'ReachesUnit','PathAxis','PathReturn','Paired','Motion','sc_pair'} & short,
                    'normalization depends on earlier return tests '+label)
            if label!='shared':
                require('SharedReturn' not in short,'earlier return test used in '+label)
        if label=='miss':
            require(not {'nine_excluded','nine_no_datum','rax_solution','sgl_frame','rw_marked',
                    'normalize_criterion','PathTurn','LocalStep'} & short,'missing comparison inferred from geometry')
        if label=='inputs':
            require(not {'rax_solution','rw_marked','sgl_frame','hs_member','datum'} & short,
                    'forward recovery uses the answer')
        if label=='select':
            require(not {'normalize_necessary','normalize_equiv','normalize_criterion'} & {
                n.split('.')[-1] for n in data[ns+'normalize_inputs'][3]},'circular implication')
            require(not {'normalize_two','normalize_four','normalize_five','normalize_nine'} & short,'example in selection')
    return data,binders,table(listing)


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='437ab7d750f75c651954213069b88674b59f71d4333343ad379804b72ffd94c6',
            'unexpected basis checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('normalize/')}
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
    out['claims.tsv']=(prior.OUT/'claims.tsv').read_bytes()
    scope=dict(json.loads((prior.OUT/'totals.json').read_text())['scope'],new_items={},definition_links=[])
    sources=[HERE/(m+'.lean') for m in NEW]+[ROOT/'audit'/'PointSyntax.lean.inc',Path(__file__).resolve()]
    totals=dict(basis_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale normalization '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified normalization and obstruction proofs with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

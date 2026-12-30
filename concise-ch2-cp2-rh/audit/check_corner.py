"""Replay the contact classification, both branches, and selection from the static conditions."""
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
import check_basis as basis
import check_normalize as normalize
import check_echo as echo
import check_diagonal as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'corner'
OUT = ROOT/'verification'/'corner'
NEW = ['RHCorner'+k for k in (
    'Transport Solve Unit Split Collapse Boolean Project Inputs Needed Criterion Closure Finite Example').split()]
GROUPS = ('pair assoc join right left cell absorb split exclusive iff thin radial loops rows boolean alternative '
          'search project joint change cases inputs needed classify criterion marked datum fold select exists '
          'finite dense example').split()


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected corner module')
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+shared.NEW+basis.NEW+normalize.NEW+echo.NEW+prior.NEW)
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
                loc[ident]=('corner/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+['RHCorner'+k for k in ('Closure','Example')]


def make_driver(base,leaves):
    driver=prior.make_driver(base,leaves).replace('"diag-', '"corner-')
    scan=(ROOT/'audit'/'PointSyntax.lean.inc').read_text()
    scan=scan.replace('Checked {defs.length} point definitions, three right-hand sides and selection input',
        'Checked {defs.length} point definitions and three equivalences with selection inputs')
    require(driver.count(scan)==1 and driver.count('PointSyntax.check checked')==1,
            'changed prior syntax check')
    more=scan.replace('PointSyntax','CornerSyntax').replace('incidence_', 'corner_')
    more=more.replace('`PathReturn, `PathAxis','`KeepsShared, `EchoContact')
    more=more.replace('`LocalAnchor, `LocalStep, ','').replace('`PathTurn,','`CrossReading,')
    more=more.replace('`corner_mark,','`corner_marked,')
    more=more.replace('  for k in [`corner_criterion,', '''
  for k in [`SendsContacts, `ReachesUnit, `PathReturn, `PathAxis, `SharedReturn,
            `LocalAnchor, `LocalStep, `PathTurn, `Normalizes, `SharedColumn, `Transmits, `PointReturn, `TestAt, `rax_solution] do
    let atom := mkApp4 (mkConst (ns ++ k)) carrier relation point point
    unless formula atom matches .error _ do throw s!"accepted excluded input atom {k}"
  for k in [`corner_criterion,''')
    more=more.replace('Rejected unrestricted motion quantification in original comparison',
        'Checked the corner classification inputs and rejected LocalStep, LocalAnchor and PathTurn as input atoms')
    more=more.replace('`corner_datum,`corner_select]', '`corner_datum,`corner_select,`corner_inputs,`corner_cases,`corner_classify]')
    more=more.replace('if k == `corner_select then', 'if [`corner_select,`corner_inputs,`corner_cases,`corner_classify].contains k then')
    return driver.replace(scan,scan+'\n'+more).replace('PointSyntax.check checked',
        'PointSyntax.check checked\n  CornerSyntax.check checked')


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
        (base.BUILD/'corner-roots').write_text('\n'.join(roots))
        (base.BUILD/'corner-groups').write_text('\n'.join(
            label+' '+replay.NS+'corner_'+label for label in GROUPS))
        (base.BUILD/'CornerCheck.lean').write_text(driver)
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
        for layer in (anchor,row,packet,polar,gauge,recovery,incidence,inward,shared,basis,normalize,echo,prior):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','CornerCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'corner-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = []
POINT = list(prior.POINT)
REQUIRES = {
    'pair':'sym pair ai bj cu h','name':'h ai bj cu','assoc':'r ee assoc xs ab xa xc',
    'hit':"sym norm ke ea as'",'join':'sym norm join ks dl off i j',
    'right':"r zero ee ff fe probe join de df ea as' ez zl",
    'left':'r zero ee ff fe probe join de df ez zl',
    'zero':'r zero ee fe de df','one':'zero fe','cell':'r ee ff both de df',
    'absorb':'r zero ee ff fe probe join both de df assoc zl absorb','silent':'ee blank h',
    'split':'r zero ee ff fe probe join both de df assoc',
    'exclusive':'r zero ee ff fe probe both de df assoc ce dc',
    'iff':'r zero ee ff fe probe join both de df assoc',
    'thin':'r zero ee ff fe probe join both de df assoc dd ez zl',
    'radial':'sym norm ee thin ks kt tu','loops':'sym norm ee thin xt',
    'rows':'sym norm zero ee ff fe probe both de df thin','boolean':'sym zero ee ff fe de df dd rows',
    'alternative':'r zero ee ff fe probe join both de df assoc',
    'search':'sym norm ee fe project','project':'sym norm zero ee probe','joint':'sym norm ee ff fe join',
    'change':'sym norm both de df ke kf h','cases':'h','inputs':'h','needed':'s','classify':'h',
    'criterion':'','equiv':'','marked':'','datum':'','fold':'s','select':'h','exists':'',
    'finite':'sym zero ee ff fe de df dd all','dense':'sym zero meet split cell','example':''
}
USES = {
    'pair':'diag_pair','assoc':'corner_pair echo_move','join':'echo_read echo_line',
    'right':'corner_join corner_hit echo_self echo_project','left':'corner_join corner_hit echo_self',
    'cell':'diag_value','absorb':'corner_assoc corner_pair corner_left corner_zero',
    'split':'corner_right corner_silent corner_absorb diag_total diag_unique','exclusive':'corner_cell corner_one diag_unique',
    'iff':'corner_split corner_exclusive','thin':'corner_left corner_right corner_assoc corner_cell',
    'radial':'echo_move echo_pin','loops':'corner_radial normalize_target','rows':'corner_radial echo_quiet',
    'boolean':'Row','alternative':'corner_split corner_iff corner_loops corner_rows corner_boolean corner_thin',
    'search':'echo_cases normalize_target','project':'echo_cases echo_self','joint':'echo_off','change':'local_corner',
    'cases':'corner_joint corner_search corner_alternative','inputs':'corner_cases diag_inputs diag_turn diag_agreement',
    'needed':'diag_needed corner_project corner_change corner_exclusive',
    'classify':'corner_cases normalize_exclude diag_criterion corner_exclusive',
    'criterion':'corner_inputs corner_needed normalize_criterion','marked':'corner_equiv normalize_mark',
    'datum':'corner_marked hs_exact_criterion','fold':'corner_needed hs_member_rule echo_orbit',
    'select':'corner_inputs corner_fold normalize_select','exists':'corner_datum corner_select hs_direct_datum',
    'finite':'corner_boolean','dense':'normalize_read normalize_dense_path','example':'normalize_four corner_finite corner_dense diag_laws'
}
MATCHES = {
    'corner_iff.match_1':('corner_iff',),
    'corner_zero.match_1':('corner_zero',),
    'corner_one.match_1':('corner_one',),
    'corner_exclusive.match_1':('corner_exclusive',)
}


def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('corner/')}
    wanted={ns+'corner_'+name for name in REQUIRES}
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
            key=n[len(ns+'corner_'):]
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
        todo=[ns+'corner_'+label]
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
        if label in GROUPS[:GROUPS.index('needed')]:
            forbidden={'rax_solution','rw_marked','sgl_frame','hs_perp_motion','datum','DirectionTests',
                'hs_member','shared_motion','normalize_criterion','corner_needed','echo_queries','early_order'}
            require(not forbidden & short,'downstream dependency '+label+' '+repr(forbidden & short))
        if label in GROUPS[:GROUPS.index('inputs')]:
            restricted={'LocalStep','LocalAnchor','echo_step','echo_agree','Slide','AxisSum','PathTurn',
                        'diag_one','diag_order','diag_tests','diag_turn','diag_inputs','hs_pair_order'}
            require(not restricted & short,'motion or arithmetic used in classification '+label+' '+repr(restricted & short))
        if label in ('inputs','select','classify'):
            require(not {'corner_example','corner_finite','corner_dense','normalize_four'} & short,
                    'finite example used in selection')
        if label=='inputs':
            require(not {'diag_order','corner_needed','corner_fold','corner_classify'} & short,'converse used')
    return data,binders,table(listing)


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='114f01cb3dcfe919aca6cbc3d281c16d8db3fc195344ebf2689819266f3264fe',
            'unexpected diagonal checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('corner/')}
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
    out['claims.tsv']=(prior.OUT/'claims.tsv').read_bytes()
    scope=dict(json.loads((prior.OUT/'totals.json').read_text())['scope'],new_items={},definition_links=[])
    sources=[HERE/(m+'.lean') for m in NEW]+[ROOT/'audit'/'PointSyntax.lean.inc',Path(__file__).resolve()]
    totals=dict(diagonal_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale corner '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed corner kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified the corner proofs with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()


"""Replay the recovered directions, second unit, row separation and selection."""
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
import check_diagonal as diagonal
import check_corner as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'silence'
OUT = ROOT/'verification'/'silence'
NEW = ['RHSilence'+k for k in (
    'Zero Column Rows Solve Opposite Group Exchange Square Live Transfer Laws Exact Polar '
    'Inputs Recovery Needed Criterion Closure').split()]
GROUPS = ('perp value unique column cover unit separate joint rows total right left loops absorb opposite '
          'assoc negative cancel exchange product pair square live fixed second transfer reverse laws frame '
          'forward return scale determined polar exact mutual supply recover inputs needed classify example '
          'criterion marked datum fold select exists').split()


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected silence module')
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+shared.NEW+basis.NEW+normalize.NEW+echo.NEW+diagonal.NEW+prior.NEW)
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
                loc[ident]=('silence/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+['RHSilence'+k for k in ('Closure',)]


def make_driver(base,leaves):
    driver=prior.make_driver(base,leaves).replace('"corner-', '"silence-')
    scan=(ROOT/'audit'/'PointSyntax.lean.inc').read_text()
    scan=scan.replace('Checked {defs.length} point definitions, three right-hand sides and selection input',
        'Checked {defs.length} point definitions and three equivalences with selection inputs')
    require(driver.count(scan)==1 and driver.count('PointSyntax.check checked')==1,
            'changed prior syntax check')
    more=scan.replace('PointSyntax','SilenceSyntax').replace('incidence_', 'silence_')
    more=more.replace('`PathReturn, `PathAxis','`KeepsShared, `EchoContact')
    more=more.replace('`LocalAnchor, `LocalStep, ','').replace('`PathTurn,','`CrossReading,')
    more=more.replace('`silence_mark,','`silence_marked,')
    more=more.replace('  for k in [`silence_criterion,', '''
  for k in [`SendsContacts, `ReachesUnit, `PathReturn, `PathAxis, `SharedReturn,
            `LocalAnchor, `LocalStep, `PathTurn, `Normalizes, `SharedColumn, `Transmits, `PointReturn, `TestAt, `rax_solution] do
    let atom := mkApp4 (mkConst (ns ++ k)) carrier relation point point
    unless formula atom matches .error _ do throw s!"accepted excluded input atom {k}"
  for k in [`silence_criterion,''')
    more=more.replace('Rejected unrestricted motion quantification in original comparison',
        'Checked the silence classification inputs and rejected LocalStep, LocalAnchor and PathTurn as input atoms')
    more=more.replace('`silence_datum,`silence_select]', '`silence_datum,`silence_select,`silence_inputs,`silence_mutual,`silence_supply,`silence_classify]')
    more=more.replace('if k == `silence_select then', 'if [`silence_select,`silence_inputs,`silence_mutual,`silence_supply,`silence_classify].contains k then')
    return driver.replace(scan,scan+'\n'+more).replace('PointSyntax.check checked',
        'PointSyntax.check checked\n  SilenceSyntax.check checked')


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
        (base.BUILD/'silence-roots').write_text('\n'.join(roots))
        (base.BUILD/'silence-groups').write_text('\n'.join(
            label+' '+replay.NS+'silence_'+label for label in GROUPS))
        (base.BUILD/'SilenceCheck.lean').write_text(driver)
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
        for layer in (anchor,row,packet,polar,gauge,recovery,incidence,inward,shared,basis,normalize,echo,diagonal,prior):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','SilenceCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'silence-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = []
POINT = list(prior.POINT)
REQUIRES = {
    'perp':'r zero ee fs fe probe both','zero':'zero perp ea','value':'sym norm zero ee perp de df h',
    'unique':'sym norm zero ee perp de df assoc h g','column':'sym norm zero ee fs probe unit unique xe ye xy ke',
    'cover':'sym norm ee probe orth','unit':'sym norm zero ee fs probe orth unit unique xe ye xy',
    # The trailing arrows in separate, rows and loops also bind proof arguments.
    'separate':'r zero ee probe orth df unit unique a a','joint':'sym norm ee orth join',
    'rows':'r zero ee probe perp de df unit assoc a a','total':'sym norm zero ee fe probe join de df ea eb',
    'right':"sym norm zero ee fe probe join de df ea as'",'left':'sym norm zero ee fe probe join de df ez zl',
    'loops':'r zero ee fe probe join both de df assoc back id a','absorb':'r zero ee fe probe join both de df assoc zl h',
    'opposite':'r zero ee fe probe join both de df assoc fill','blank':'sym norm zero fe probe de df ea',
    'assoc':'r ee fe probe both de df assoc ab xa xc','negative':'r zero ee fe both de df comm h',
    'cancel':"r zero ee fe probe both de df assoc perp ay by' yc",
    'exchange':'r zero ee perp probe both de df assoc fill comm opposite ab ba',
    'product':'sym comm pair','pair':'sym norm comm fs','square':'sym norm pair uv hit xi ij',
    'live':'sym norm zero ee fe join df unit pair fu fv uv hit ea',
    'fixed':'r zero ee perp probe join both de df unit assoc fill comm opposite pair fu fv uv hit',
    'second':'r zero ee perp probe join both de df unit assoc comm',
    'transfer':'r ee perp probe de df unit ke h','replace':'sym norm fs fu ui h',
    'reverse':'r zero ee perp probe join both de df unit fu uu ke ku h',
    'laws':'r zero ee perp probe join both de df unit assoc fu uu le lu',
    'frame':'r zero ee perp probe join de df unit assoc comm',
    'forward':'same ke h','return':'sym norm ee zero same h','scale':'sym norm ee zero same us h',
    'determined':'sym norm zero ee fe same assoc h g','polar':'r zero ee probe orth df same assoc',
    'exact':'r zero ee fe probe join both de df unit ke rep',
    'mutual':'h','supply':'h','recover':'h','inputs':'h','needed':'s','classify':'h','example':'',
    'criterion':'','equiv':'','marked':'','datum':'','fold':'s','select':'h','exists':''
}
USES = {
    'perp':'echo_silent echo_quiet','value':'echo_separate','unique':'silence_value silence_zero',
    'column':'echo_self echo_project','cover':'echo_move','unit':'silence_column silence_cover',
    'separate':'silence_unit diag_pair echo_separate','joint':'echo_off','rows':'silence_unique silence_separate',
    'total':'echo_cross echo_project','right':'corner_join corner_hit echo_self','left':'corner_join corner_hit normalize_target',
    'loops':'corner_loops silence_left corner_pair','absorb':'corner_assoc corner_pair silence_left corner_zero',
    'opposite':'silence_absorb silence_loops silence_right','assoc':'silence_blank corner_assoc',
    'negative':'echo_move corner_pair','cancel':'silence_assoc silence_zero','exchange':'silence_negative silence_cancel',
    'product':'sc_join sc_swap','pair':'silence_product echo_orbit','square':'echo_pin sc_join',
    'live':'silence_square echo_project normalize_target','fixed':'silence_live silence_exchange echo_pin',
    'second':'silence_opposite silence_pair silence_fixed','transfer':'corner_pair silence_blank',
    'reverse':'silence_replace silence_transfer silence_total','laws':'silence_reverse silence_transfer',
    'frame':'silence_second silence_rows silence_laws','forward':'CrossReading','return':'echo_separate',
    'scale':'silence_return corner_pair','determined':'silence_scale echo_quiet','polar':'silence_separate silence_determined silence_perp',
    'exact':'diag_unique echo_cross echo_project','mutual':'silence_forward silence_polar silence_joint',
    'supply':'silence_frame corner_search diag_products','recover':'silence_exact silence_perp',
    'inputs':'silence_supply silence_mutual corner_inputs','needed':'corner_needed silence_recover',
    'classify':'silence_mutual silence_supply corner_classify','example':'corner_example silence_recover',
    'criterion':'silence_inputs silence_needed normalize_criterion','marked':'silence_equiv normalize_mark',
    'datum':'silence_marked hs_exact_criterion','fold':'silence_needed hs_member_rule echo_orbit',
    'select':'silence_inputs silence_fold normalize_select','exists':'silence_datum silence_select hs_direct_datum'
}
MATCHES = {}


def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('silence/')}
    wanted={ns+'silence_'+name for name in REQUIRES}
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
            key=n[len(ns+'silence_'):]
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
        todo=[ns+'silence_'+label]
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
                'hs_member','shared_motion','normalize_criterion','silence_needed','echo_queries','early_order'}
            require(not forbidden & short,'downstream dependency '+label+' '+repr(forbidden & short))
        if label in GROUPS[:GROUPS.index('inputs')]:
            restricted={'LocalStep','LocalAnchor','echo_step','echo_agree','Slide','AxisSum','PathTurn',
                        'diag_one','diag_order','diag_tests','diag_turn','diag_inputs','corner_inputs','corner_cases','corner_example','diag_total','corner_thin','diag_slide'}
            require(not restricted & short,'downstream result used in geometric recovery '+label+' '+repr(restricted & short))
        if label in ('inputs','select','classify'):
            require(not {'silence_example','corner_example','corner_finite','corner_dense','normalize_four'} & short,
                    'finite example used in selection')
        if label in ('polar','rows','determined','separate','column','unit','unique'):
            require(not {'diag_unique','diag_value','silence_opposite','silence_second','hs_pair_order'} & short,
                    'separation used for determinacy')
        if label in ('supply','mutual','inputs'):
            require(not {'silence_recover','silence_exact','corner_needed','silence_needed'} & short,
                    'converse used for a forward obligation')
        if label=='inputs':
            require(not {'diag_order','silence_needed','silence_fold','silence_classify'} & short,'converse used')
    return data,binders,table(listing)


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='f6ba8e7e6346be5b4c733c73e86778c920f6dea785248814e9e49617fcc31802',
            'unexpected corner checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('silence/')}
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
    totals=dict(corner_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale silence '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed silence kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified the silence proofs with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()



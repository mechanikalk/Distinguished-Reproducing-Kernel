"""Replay the complete register with diagonal readings and the construction of both motions."""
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
import check_echo as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'diagonal'
OUT = ROOT/'verification'/'diagonal'
NEW = ['RHDiag'+k for k in (
    'Transfer Agreement Reverse Slide Corner Order Addition Pencil Reading Left Right Scale '
    'Normalized Turn Products Cross Laws Sum Inputs Needed Criterion Closure').split()]
GROUPS = ('transfer agreement predecessor reflect slide single column pull pin order negate add translate pencil '
          'first whole left right scale extend axial normalized turn line products total unique one tests laws sum '
          'inputs needed criterion marked datum fold select exists').split()


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected diagonal module')
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+shared.NEW+basis.NEW+normalize.NEW+prior.NEW)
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
                loc[ident]=('diagonal/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+['RHDiag'+k for k in ('Closure',)]


def make_driver(base,leaves):
    driver=prior.make_driver(base,leaves).replace('"echo-', '"diag-')
    scan=(ROOT/'audit'/'PointSyntax.lean.inc').read_text()
    scan=scan.replace('Checked {defs.length} point definitions, three right-hand sides and selection input',
        'Checked {defs.length} point definitions and three equivalences with selection inputs')
    require(driver.count(scan)==1 and driver.count('PointSyntax.check checked')==1,
            'changed prior syntax check')
    more=scan.replace('PointSyntax','DiagonalSyntax').replace('incidence_', 'diag_')
    more=more.replace('`PathReturn, `PathAxis','`KeepsShared, `EchoContact')
    more=more.replace('`LocalAnchor, `LocalStep, ','').replace('`PathTurn,','`CrossReading,')
    more=more.replace('`diag_mark,','`diag_marked,')
    more=more.replace('  for k in [`diag_criterion,', '''
  for k in [`SendsContacts, `ReachesUnit, `PathReturn, `PathAxis, `SharedReturn,
            `LocalAnchor, `LocalStep, `PathTurn, `Normalizes, `SharedColumn, `Transmits, `PointReturn, `TestAt, `rax_solution] do
    let atom := mkApp4 (mkConst (ns ++ k)) carrier relation point point
    unless formula atom matches .error _ do throw s!"accepted excluded input atom {k}"
  for k in [`diag_criterion,''')
    more=more.replace('Rejected unrestricted motion quantification in original comparison',
        'Checked diagonal readings and rejected LocalStep, LocalAnchor and PathTurn as input atoms')
    return driver.replace(scan,scan+'\n'+more).replace('PointSyntax.check checked',
        'PointSyntax.check checked\n  DiagonalSyntax.check checked')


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
        (base.BUILD/'diag-roots').write_text('\n'.join(roots))
        (base.BUILD/'diag-groups').write_text('\n'.join(
            label+' '+replay.NS+'diag_'+label for label in GROUPS))
        (base.BUILD/'DiagonalCheck.lean').write_text(driver)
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
        for layer in (anchor,row,packet,polar,gauge,recovery,incidence,inward,shared,basis,normalize,prior):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','DiagonalCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'diag-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = ['CrossReading']
POINT = [k for k in prior.POINT if k not in {'LocalAnchor','LocalStep','PathTurn'}]+DEFS
REQUIRES = {
    'axis':'r ee fe both ea av','unit':'r zero ee fe we wf fb xe xb','common':'sym p ke de ez ea xz yz',
    'pair':'sym pair ix jb','transfer':'r zero ee fe probe both total axis ke de fb fc ez ea xy xb yc bz cz',
    'agreement':'r zero ee ff fe probe join both de df test a a a a a',
    'predecessor':'r zero ee ff fe probe de df ce dc','reflect':'r zero ee ff fe probe join both de df test ce dc',
    'forward':'h','slide':'r zero ee fe eq en no','single':'r zero ee fe eq ab ac',
    'column':'r zero ee ff fe probe eq de df ce we same','pull':'r zero ee ff fe probe eq de df dc pair dx xv vw',
    'pin':'sym p left right xi xj it jt ya yb','order':'r zero ee ff fe probe join eq de df pencil turn',
    'negate':'r zero ee fe eq slide comm','join':'single ab bx ay','add':'r zero ee fe eq slide comm ea eb ab',
    'translate':'r zero ee ff fe eq slide pf','pencil':'r zero ee ff fe probe join eq slide pf',
    'flip':'sym zero slide single oe no pair en ny',
    'negative':'r zero ee ff fe eq slide single comm no pair en fj pf qe pq',
    'first':'r zero ee ff fe probe eq slide single comm de df ce dc',
    'reach':'sym norm kt ka','whole':'r zero ee fe probe','read':'sym norm ee whole ke ea',
    'left':'r zero ee ff fe probe eq de df whole se xy wz m',
    'right':'r zero ee ff fe probe eq slide comm whole tf pf ea ap wz m',
    'scale':'sym comm pair xy vu m','extend':'r ee comm pair xy vu xu',
    'axial':'r ee ff comm fj jj ea fb m n',
    'normalized':'r zero ee ff fe probe eq slide comm de df fj jj ej pf qe pq',
    'turn':'r zero ee ff fe probe join eq slide comm de df ce dc',
    'line':'r zero ee ff fe probe join both de df test turn','products':'r ee',
    'total':'r zero ee ff fe probe join de df ea eb','value':'r both df h xa xt ft tb',
    'unique':'r both de df h g','one':'r ee fe both de df ea eb',
    'tests':'r zero ee ff fe probe join both de df unit assoc a a a a a a','laws':'r zero ee fe both de df total test',
    'sum':'r zero ee ff fe probe join eq slide de df ea eb ec',
    'inputs':'h','needed':'s','criterion':'','equiv':'','marked':'','datum':'','fold':'s','select':'h','exists':''
}
USES = {
    'transfer':'diag_unit diag_common diag_pair echo_move','agreement':'diag_transfer echo_agree echo_cross',
    'predecessor':'echo_self echo_project','reflect':'diag_agreement diag_predecessor cancel_left step_all',
    'slide':'cancel_left cancel_identity step_input step_output','single':'cancel_identity axis_slide_chain',
    'column':'diag_unit echo_separate','pull':'diag_column spin_silent','pin':'echo_pin',
    'order':'diag_pull diag_pin','negate':'axis_sum_pair','add':'diag_negate diag_join',
    'translate':'axis_sum_total','pencil':'diag_translate echo_off echo_move',
    'first':'diag_negative diag_flip diag_predecessor','whole':'spin_name raw_whole',
    'left':'diag_read diag_unit','right':'diag_add diag_single early_pair_first',
    'scale':'hs_pair_order','extend':'diag_scale spin_silent','axial':'diag_scale echo_move',
    'normalized':'diag_axial diag_left diag_right diag_translate','turn':'diag_normalized diag_extend diag_first diag_pencil',
    'line':'diag_order diag_turn diag_reflect diag_slide','products':'diag_pin incidence_extend',
    'total':'echo_cross echo_project','unique':'diag_value echo_separate','one':'local_corner local_rename',
    'tests':'diag_value diag_unique diag_one','laws':'diag_one step_output','sum':'diag_total diag_single axis_sum_total',
    'inputs':'diag_tests diag_agreement diag_reflect diag_slide diag_products diag_turn',
    'needed':'diag_line diag_laws diag_products shared_motion echo_queries',
    'criterion':'diag_inputs diag_needed normalize_criterion','marked':'diag_equiv normalize_mark',
    'datum':'diag_marked hs_exact_criterion','fold':'diag_needed hs_member_rule echo_orbit',
    'select':'diag_inputs diag_fold normalize_select','exists':'diag_datum diag_select hs_direct_datum'
}
MATCHES = {
    'diag_predecessor.match_1':('diag_predecessor',),
    'diag_right.match_1':('diag_right',),
    'diag_unit.match_1':('diag_unit',),
    'diag_unit.match_2':('diag_unit',),
    'diag_whole.match_1':('diag_whole',)
}


def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('diagonal/')}
    wanted={ns+'diag_'+name for name in REQUIRES}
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
            key=n[len(ns+'diag_'):]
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
        todo=[ns+'diag_'+label]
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
                'hs_member','shared_motion','normalize_criterion','diag_needed','echo_queries','early_order'}
            require(not forbidden & short,'downstream dependency '+label+' '+repr(forbidden & short))
        if label in ('total','unique','whole','products'):
            require(not {'LocalStep','LocalAnchor','echo_step','echo_agree','Slide'} & short,'uses a step '+label)
        if label in ('transfer','agreement','predecessor','reflect','slide','single','negate','add','translate',
                     'pencil','whole','left','right','scale','axial','products','total','unique','one','tests','laws','sum'):
            require(not {'TestAt','PathTurn','TurnAt','echo_turn','diag_turn','diag_order'} & short,
                    'uses a turn '+label)
        if label=='inputs':
            require(not {'diag_line','diag_order','diag_needed','diag_laws','diag_fold'} & short,
                    'unproved cyclicity or converse')
    return data,binders,table(listing)


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='2d0f89cec79069c039f5953e6b64f019eb9957657c44d42b5968aa82dd722b23',
            'unexpected contact checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('diagonal/')}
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
    totals=dict(echo_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale diagonal '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed diagonal kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified the diagonal proofs with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

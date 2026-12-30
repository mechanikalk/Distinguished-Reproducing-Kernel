"""Replay the complete register with the contact, step and partial turn recovery proofs."""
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
import check_normalize as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'echo'
OUT = ROOT/'verification'/'echo'
NEW = ['RHEcho'+k for k in (
    'Path Contact Live Pair Axes Read Cross Step Match Turn Separate Agreement Off Inputs Tests Criterion Closure').split()]
GROUPS = ('contact cover fixed pair orbit move quiet project cross diagram step possible hits turn '
          'agree unique silent turn_all forward inputs queries needed criterion marked datum fold select exists').split()


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected echo module')
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+shared.NEW+basis.NEW+prior.NEW)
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
                loc[ident]=('echo/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+['RHEcho'+k for k in ('Closure',)]


def make_driver(base,leaves):
    driver=prior.make_driver(base,leaves).replace('"normalize-', '"echo-')
    scan=(ROOT/'audit'/'PointSyntax.lean.inc').read_text()
    scan=scan.replace('Checked {defs.length} point definitions, three right-hand sides and selection input',
        'Checked {defs.length} point definitions and three equivalences with selection inputs')
    require(driver.count(scan)==1 and driver.count('PointSyntax.check checked')==1,
            'changed prior syntax check')
    more=scan.replace('PointSyntax','EchoSyntax').replace('incidence_', 'echo_')
    more=more.replace('`PathReturn, `PathAxis','`KeepsShared, `EchoContact')
    more=more.replace('`echo_mark,','`echo_marked,')
    more=more.replace('  for k in [`echo_criterion,', '''
  for k in [`SendsContacts, `ReachesUnit, `PathReturn, `PathAxis, `SharedReturn,
            `Normalizes, `SharedColumn, `Transmits, `PointReturn, `TestAt, `rax_solution] do
    let atom := mkApp4 (mkConst (ns ++ k)) carrier relation point point
    unless formula atom matches .error _ do throw s!"accepted excluded input atom {k}"
  for k in [`echo_criterion,''')
    more=more.replace('Rejected unrestricted motion quantification in original comparison',
        'Checked contact recovery and rejected the previous normalization and motion tests as input atoms')
    return driver.replace(scan,scan+'\n'+more).replace('PointSyntax.check checked',
        'PointSyntax.check checked\n  EchoSyntax.check checked')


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
        (base.BUILD/'echo-roots').write_text('\n'.join(roots))
        (base.BUILD/'echo-groups').write_text('\n'.join(
            label+' '+replay.NS+'echo_'+label for label in GROUPS))
        (base.BUILD/'EchoCheck.lean').write_text(driver)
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
        for layer in (anchor,row,packet,polar,gauge,recovery,incidence,inward,shared,basis,prior):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','EchoCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'echo-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = ['EchoContact']
POINT = [k for k in prior.POINT if k!='Normalizes']+DEFS
REQUIRES = {
    'name':'r a','change':'r p','path':'sym p et ex xs',
    'reverse':'h','symmetry':'r a','normal':'r','row':'sym p kt','contact':'',
    'cover':'sym p et','cases':'sym p et','fixed':'sym p et m ee',
    'pair':'sym p et h','orbit':'sym p et','move':'sym p et ex xs',
    'line':'sym p et ex xs','quiet':'sym p et fe ea fb','off':"sym p et fe ea fb as' bu",
    'read':'sym p ks kt xt yt','project':'sym p zero ki read','self':'sym p zero ks read',
    'cross':'sym p zero et fs fe probe join next','diagram':'sym p zero et fs fe probe join next',
    'step':'r zero et fs fe probe join','possible':'r zero et fs fe',
    'pin':'sym p r xi yj xt it','hits':'sym p xt ys','run':'sym p ee fe',
    'mark':'sym p ee fe','turn':'r ee fe fx','separate':'sym p ik ix iy same',
    'anchor':'sym p one de df exy l r','agree':'r one xu yv','unique':'r both xu xv',
    'silent':'r zero et fs fe probe both miss','turn_all':'r zero ee fs fe probe both turn',
    'forward':'r ee fe probe one send ke ea same xu av','inputs':'h','queries':'s','needed':'s',
    'criterion':'','equiv':'','marked':'','datum':'','fold':'s','select':'h','exists':''
}
USES = {
    'contact':'echo_normal echo_symmetry echo_row echo_path normalize_target',
    'cover':'echo_path inward_fixed normalize_route','fixed':'echo_cases inward_fixed',
    'pair':'echo_fixed echo_path shared_send','orbit':'echo_pair echo_path','move':'echo_orbit sc_join',
    'quiet':'echo_move','project':'echo_move echo_read','cross':'echo_self echo_off echo_quiet',
    'diagram':'echo_cross echo_project echo_self','step':'echo_contact echo_diagram',
    'possible':'echo_contact echo_diagram','hits':'echo_pin',
    'turn':'echo_run echo_hits echo_move raw_axis_total raw_transpose raw_second',
    'agree':'echo_anchor echo_separate local_rename','unique':'echo_agree',
    'silent':'echo_self echo_quiet','turn_all':'echo_silent echo_turn','forward':'echo_agree',
    'inputs':'echo_step echo_turn_all echo_forward','queries':'self_dichotomy self_project echo_cases',
    'needed':'echo_queries shared_motion lift_two_axes','criterion':'echo_needed echo_inputs normalize_criterion',
    'marked':'echo_equiv normalize_mark','datum':'echo_marked hs_exact_criterion',
    'fold':'echo_needed echo_orbit hs_member_rule hs_both_inputs',
    'select':'echo_inputs echo_fold normalize_select','exists':'echo_datum echo_select hs_direct_datum'
}
MATCHES = {
    'echo_orbit.match_1':('echo_orbit',),
    'echo_project.match_1':('echo_project',),
    'echo_turn.match_1':('echo_turn',),
    'echo_turn.match_2':('echo_turn',)
}


def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('echo/')}
    wanted={ns+'echo_'+name for name in REQUIRES}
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
    require(set(data[ns+'EchoContact'][3])=={'And','Exists','Contact.A','Contact.Agree',ns+'ContactPath',ns+'KeepsShared'},
            'contact formula depends on another predicate')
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
            key=n[len(ns+'echo_'):]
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
        todo=[ns+'echo_'+label]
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
        if label in GROUPS[:GROUPS.index('queries')]:
            require(not {'rax_solution','rw_marked','sgl_frame','hs_perp_motion','datum',
              'DirectionTests','hs_member','echo_needed','echo_queries','shared_motion','normalize_criterion'} & short,
              'forward reasoning uses geometry '+label)
        if label in ('contact','cover','fixed','pair','orbit','move','quiet','project','cross','hits','turn','silent','turn_all'):
            require(not {'LocalStep','LocalAnchor','echo_step','echo_agree'} & short,'unproved step '+label)
        if label not in ('turn','turn_all','inputs') and label in GROUPS[:GROUPS.index('queries')]:
            require(not {'TestAt','PathTurn','TurnAt','echo_turn','echo_mark'} & short,'unproved turn '+label)
        if label in ('step','possible','cross','diagram'):
            require(not {'echo_agree','echo_forward','lift_equality','echo_unique',
              'PathAxis','ContactForward','Reproduce','Slide'} & short,'step uses later tests '+label)
        if label in ('contact','cover','fixed','pair','orbit','move'):
            require(not {'normalize_loop','normalize_axis','shared_inverse','shared_pair','inward_both'} & short,
                    'unmarked proof uses diagonal '+label)
    return data,binders,table(listing)


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='4f81b906dd77d7be634a1dfed18f407564838a3880f8192dd6ea8bbcb97c5a12',
            'unexpected normalization checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('echo/')}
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
    totals=dict(normalize_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale echo '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed echo kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified contact and displacement proofs with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

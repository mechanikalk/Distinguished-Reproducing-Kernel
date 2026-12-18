"""Replay the comparison and agreement proofs through kernel selection."""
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
import check_corner as corner
import check_silence as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'exact'
OUT = ROOT/'verification'/'exact'
NEW = ['RHExact'+k for k in (
    'Cell Column Order Return Agreement Incidence Geometry Reading Inputs Converse Needed Criterion Closure Boundary').split()]


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected exact module')
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+shared.NEW+basis.NEW+normalize.NEW+echo.NEW+diagonal.NEW+corner.NEW+prior.NEW)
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
                loc[ident]=('exact/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+['RHExact'+k for k in ('Closure','Boundary')]


def make_driver(base,leaves):
    driver=prior.make_driver(base,leaves).replace('"silence-', '"exact-')
    scan=(ROOT/'audit'/'PointSyntax.lean.inc').read_text()
    scan=scan.replace('Checked {defs.length} point definitions, three right-hand sides and selection input',
        'Checked {defs.length} point definitions and three equivalences with selection inputs')
    require(driver.count(scan)==1 and driver.count('PointSyntax.check checked')==1,
            'changed prior syntax check')
    more=scan.replace('PointSyntax','ExactSyntax').replace('incidence_', 'exact_')
    more=more.replace('`PathReturn, `PathAxis','`ExactChange, `ReturnedCell')
    more=more.replace('`LocalAnchor, `LocalStep, ','').replace('`PathTurn,','`CrossReading,')
    more=more.replace('`exact_mark,','`exact_marked,')
    more=more.replace('  for k in [`exact_criterion,', '''
  for k in [`EchoContact, `KeepsShared, `hs_pair_order, `SendsContacts, `ReachesUnit, `PathReturn, `PathAxis, `SharedReturn,
            `LocalAnchor, `LocalStep, `PathTurn, `Normalizes, `SharedColumn, `Transmits, `PointReturn, `TestAt, `rax_solution] do
    let atom := mkApp4 (mkConst (ns ++ k)) carrier relation point point
    unless formula atom matches .error _ do throw s!"accepted excluded input atom {k}"
  for k in [`exact_criterion,''')
    more=more.replace('Rejected unrestricted motion quantification in original comparison',
        'Checked the exact classification inputs and rejected LocalStep, LocalAnchor and PathTurn as input atoms')
    more=more.replace('`exact_datum,`exact_select]', '`exact_datum,`exact_select,`exact_inputs,`exact_supply]')
    more=more.replace('if k == `exact_select then', 'if [`exact_select,`exact_inputs,`exact_supply].contains k then')
    return driver.replace(scan,scan+'\n'+more).replace('PointSyntax.check checked',
        'PointSyntax.check checked\n  ExactSyntax.check checked')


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
        (base.BUILD/'exact-roots').write_text('\n'.join(roots))
        (base.BUILD/'exact-groups').write_text('\n'.join(
            label+' '+replay.NS+'exact_'+label for label in GROUPS))
        (base.BUILD/'ExactCheck.lean').write_text(driver)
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
        for layer in (anchor,row,packet,polar,gauge,recovery,incidence,inward,shared,basis,normalize,echo,diagonal,corner,prior):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','ExactCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'exact-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = ['ExactChange','ReturnedCell']
POINT = [n for n in prior.POINT if n not in {'EchoContact','KeepsShared'}]+DEFS
REQUIRES = {
    'identity':'p','shared':'p','echo':'r','column':'sym p pair other kt keep xi ij xl lm',
    'commute':'sym p aj change other xi iu xl lm','twice':'sym h vs ky yt','axis':'sym kt h',
    'square':'sym p kt h pair other xi ij xl lm','order':'r','upgrade':'sym p comm aj shared',
    'restore':'sym p comm kt kv read','positive':'','cells':'ij','two':'sym p equalize et off ex fy',
    'blank':'sym p ij project equalize miss','perp':'sym p equalize zero et','polar':'sym p equalize zero et',
    'join':'sym p equalize zero project off','exception':'sym p equalize ee de df miss',
    'geometry':'ij h','unit':'zero fe quiet law a a','assoc':'r both de df fill law a a a',
    'reading':'r zero ee perp probe join both de df unit assoc a a a a','supply':'h','inputs':'h',
    'equalize':'w','transfer':'r zero ee perp probe join both de df unit fg le lg h',
    'uniform':'h a a a a a a a','needed':'s','criterion':'','equiv':'','marked':'','datum':'',
    'fold':'s','select':'h','exists':'','four':'','full':''
}
USES = {
    'identity':'incidence_lift','shared':'exact_identity','echo':'exact_shared echo_contact',
    'column':'diag_pin','commute':'exact_column incidence_lift echo_pair','twice':'exact_shared normalize_second',
    'axis':'exact_shared normalize_second','square':'exact_axis exact_twice exact_commute diag_pin',
    'order':'exact_square exact_echo','upgrade':'incidence_compare incidence_pair echo_pair',
    'restore':'exact_upgrade echo_path','positive':'exact_echo exact_order exact_restore',
    'cells':'exact_positive exact_axis exact_restore','two':'echo_line','blank':'normalize_target ge_touch',
    'perp':'echo_quiet','polar':'exact_perp echo_line','join':'exact_perp normalize_target','exception':'exact_two',
    'geometry':'exact_cells exact_blank exact_polar exact_join exact_two exact_exception',
    'unit':'corner_one','assoc':'diag_unique corner_name','reading':'silence_total silence_transfer diag_unique',
    'supply':'exact_geometry exact_unit exact_assoc diag_products','inputs':'exact_supply silence_supply corner_inputs',
    'equalize':'rsl_join rsl_move af_shorten','transfer':'silence_transfer silence_replace diag_unique',
    'uniform':'exact_transfer exact_reading silence_rows','needed':'exact_uniform exact_cells exact_equalize silence_needed',
    'criterion':'exact_inputs exact_needed normalize_criterion','equiv':'exact_criterion normalize_criterion',
    'marked':'exact_equiv normalize_mark','datum':'exact_marked hs_exact_criterion',
    'fold':'exact_needed exact_upgrade hs_member_rule echo_orbit','select':'exact_inputs exact_fold normalize_select',
    'exists':'exact_datum exact_select hs_direct_datum','four':'silence_example exact_exception exact_cells exact_uniform',
    'full':'exact_needed'
}
GROUPS = list(REQUIRES)
# Kernel-generated cases for anonymous tuple patterns. Each helper must
# be used only by the declaration which generated it.
MATCHES = {'exact_'+n+'.match_1':['exact_'+n] for n in 'axis cells equalize join perp unit'.split()}


def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('exact/')}
    wanted={ns+'exact_'+name for name in REQUIRES}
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
    require(set(data[ns+'ExactChange'][3])=={'And','Exists','Contact.A',ns+'ContactPath',ns+'PathMatch'},
            'unexpected change formula')
    require(set(data[ns+'ReturnedCell'][3])=={'And','Or','Not','Exists','Iff','Contact.A','Contact.Agree',
        ns+'ContactPath',ns+'ExactChange'},'unexpected cell formula')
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
            key=n[len(ns+'exact_'):]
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
        todo=[ns+'exact_'+label]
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
        if label not in {'four','full'}:
            require(not {'exact_four','exact_full','silence_example','corner_example','normalize_four'} & short,
                    'boundary example used in proof '+label)
        if label in GROUPS[:GROUPS.index('inputs')+1]:
            forbidden={'rax_solution','rw_marked','sgl_frame','hs_perp_motion','datum','DirectionTests',
                'hs_member','shared_motion','normalize_criterion','exact_needed','echo_queries','early_order',
                'silence_needed','exact_uniform','silence_fold','exact_equalize','exact_criterion'}
            require(not forbidden & short,'downstream dependency '+label+' '+repr(forbidden & short))
        if label in GROUPS[:GROUPS.index('inputs')]:
            restricted={'LocalStep','LocalAnchor','echo_step','echo_agree','Slide','AxisSum','PathTurn',
                        'diag_one','diag_order','diag_tests','diag_turn','diag_inputs','corner_inputs',
                        'corner_cases','diag_total','diag_slide','silence_inputs','silence_second'}
            require(not restricted & short,'motion or frame used '+label+' '+repr(restricted & short))
        if label in GROUPS[:GROUPS.index('geometry')+1]:
            require(not {'CrossReading','diag_products','exact_supply','exact_unit','exact_assoc'} & short,
                    'reading law used before geometry '+label)
        if label in ('column','commute','twice','axis','square','order'):
            require(not {'exact_upgrade','exact_restore','exact_positive','exact_cells','exact_geometry',
                         'exact_perp','exact_blank','exact_two','exact_join'} & short,'converse or geometry used for order')
        if label in ('supply','inputs'):
            require(not {'exact_reading','diag_order','exact_transfer','exact_fold','silence_classify'} & short,
                    'converse used in forward proof')
    return data,binders,table(listing)


def criterion(ns,data,binders):
    """Count definitions used by the *hypothesis* independently of its proof and conclusion."""
    base=['Contact.Row','Contact.A','Contact.Agree','SharedContact','ContactPath','PathMatch',
          'ExactChange','ReturnedCell']
    goals=[('order','r',base),('geometry','h',base),('supply','h',base+['CrossReading']),
           ('inputs','h',base+['CrossReading']),
           ('select','h',base+['CrossReading','PathSum','PathOpposite','PathLevel'])]
    out=[['theorem','hypothesis','definition','use','direct_definition_dependencies']]
    logic={'And','Or','Not','Iff','False','Exists'}
    for label,var,names in goals:
        key=ns+'exact_'+label
        refs=[ds for v,p,_,ds in binders[key][1] if p and v==var]
        require(len(refs)==1,'missing comparison hypothesis '+label)
        direct=set(refs[0])
        stop=logic|({'Eq'} if label=='select' else set())
        used=set()
        todo=list(direct)
        while todo:
            k=todo.pop()
            if k in stop or k in used:
                continue
            require(data[k][1]=='definition','nondefinition in input '+label+' '+k)
            used.add(k)
            todo.extend(data[k][3])
        expected={n if n.startswith('Contact.') else ns+n:n for n in names}
        require(used==expected.keys(),'changed point definitions '+label+' '+repr(used^expected.keys()))
        for k,n in expected.items():
            out.append(['exact_'+label,var,n,'direct' if k in direct else 'expanded',
                        c.show(sorted(expected[d] for d in data[k][3] if d in used))])
    return table(out)


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='10a16e90adf75fec61901c0e9a4e3e9908344381917ae16469dce1bd919b52f8',
            'unexpected silence checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('exact/')}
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
    out['criterion.tsv']=criterion(replay.NS,data,binders)
    out['claims.tsv']=(prior.OUT/'claims.tsv').read_bytes()
    scope=dict(json.loads((prior.OUT/'totals.json').read_text())['scope'],new_items={},definition_links=[])
    sources=[HERE/(m+'.lean') for m in NEW]+[ROOT/'audit'/'PointSyntax.lean.inc',Path(__file__).resolve()]
    totals=dict(silence_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale exact '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed exact kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified the exact proofs with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

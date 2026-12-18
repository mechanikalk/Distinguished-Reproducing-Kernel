"""Replay the complete register with the single-cell and pattern proofs."""
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import os
import re
import sys
from collections import Counter

import check_register as c
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'anchor'
OUT = ROOT/'verification'/'anchor'
NEW = ['RHAnchor'+k for k in 'Cell Turn Contact Pattern Level Signed Detect Compare Closure Return'.split()]
GROUPS = 'roots level turn contact opposite detect restore tables unique limit selection return'.split()
HOOK = ROOT/'audit'/'AnchorCalls.lean.inc'


def local_sources(base,replay):
    loc,leaves=c.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected anchor module')
    seen=set(modules())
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
                loc[ident]=('anchor/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+[NEW[-1]]


def make_driver(base,leaves):
    s=c.make_driver(base,leaves)
    helper,inspect=HOOK.read_text().split('-- inspect applications\n')
    for find,replace in [
        ('open Elab Command in\nrun_cmd do',helper+'\nopen Elab Command in\nrun_cmd do'),
        ('  let book ← recordBook input checked',inspect+'  let book ← recordBook input checked'),
        ('toJson count,book]', 'toJson count,book,Json.arr calls]')]:
        require(s.count(find)==1,'driver context changed')
        s=s.replace(find,replace)
    return s.replace('"register-','"anchor-')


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
        (base.BUILD/'anchor-roots').write_text('\n'.join(roots))
        (base.BUILD/'anchor-groups').write_text('\n'.join(
            label+' '+replay.NS+'anchor_'+label for label in GROUPS))
        (base.BUILD/'AnchorCheck.lean').write_text(driver)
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
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','AnchorCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'anchor-audit.json').read_bytes()
    finally:
        os.close(fd)


REQUIRES = {
 'scalar':'w az','read':'s','separate':'s ka lb a a','pair':'s ka lb','tables':'s ka lb',
 'marks':'s loop','turn':'s loop ff quiet','contact':'s','opposite':'face cells',
 'roots':'w','rotated':'w k l xy ea dz nd kz same root ne','flat':'w k l','level':'s',
 'blank':'face link out','signed':'face link','once':'face link out live',
 'partner':'s','partner_level':'s','detect':'face cells','restore':'face cells out live',
 'repeat':'s t','links':'a b eq','rival':'s t','compare':'s t','limit':'s',
 'admit':'h','selection':'h','unique':'s t patterns ka lb','actions':'s','return':''}
USES = {
 'roots':'sixth_pair sixth_square sixth_distinct hs_cube_product',
 'level':'anchor_flat anchor_rotated anchor_roots hs_match_ambiguity hs_shared_inverse',
 'opposite':'hs_single_data hs_isometry_of hs_face_cells',
 'detect':'anchor_opposite anchor_level anchor_partner_level',
 'restore':'anchor_signed anchor_detect',
 'tables':'anchor_separate anchor_scalar anchor_pair hs_rebase_solution',
 'turn':'anchor_marks hs_motion_twice spin_only spin_canonical',
 'contact':'contact_tests anchor_turn spin_only',
 'unique':'anchor_detect anchor_rival anchor_compare',
 'limit':'act_opposite anchor_repeat anchor_compare',
 'selection':'anchor_admit anchor_detect hs_exact_decode shear_selection shear_equation shear_shared',
 'return':'anchor_selection anchor_actions hs_exact_criterion'}
CALLS='contact_blank contact_clear contact_constant contact_decide contact_forbid contact_output contact_pole contact_project spin_only'.split()


def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('anchor/')}
    wanted={ns+'anchor_'+name for name in REQUIRES}
    expected=wanted|{ns+'PatternOpposite',ns+'PatternContact'}
    require(changed==expected and not changed & old.keys(),'module scope')
    helpers={ns+'anchor_'+k for k in ['once.match_1','once.match_2','pair.match_1','tables.match_1']}
    require(len(rows)==len(data) and data.keys()==old.keys()|expected|helpers,'missing or extra declarations')
    for n in helpers:
        require(data[n][1]=='definition' and n in data[n.split('.match_')[0]][3] and
                set(data[n][4])<=set(data[n][3])<=data.keys(),'unexpected auxiliary '+n)
    require(len(args)==len(binders) and binders.keys()==earlier.keys()|wanted,'wrong statements')
    for n,r in old.items():
        require(data[n]==r,'changed earlier declaration '+n)
    for n,a in earlier.items():
        require(binders[n]==a,'changed earlier argument '+n)
    listing=[['name','kind','module','line','proof_inputs','local_dependencies']]
    for n in sorted(changed):
        m,line,kind=loc[n]
        _,k,sig,deps,types=data[n]
        require(k==kind and set(types)<=set(deps)<=data.keys(),'bad declaration '+n)
        conditions=[]
        if n in wanted:
            key=n[len(ns+'anchor_'):]
            proof_args=[(v,h) for v,p,h,_ in binders[n][1] if p]
            require([v for v,h in proof_args]==REQUIRES[key].split(),'wrong assumptions '+n+repr(proof_args))
            if key in ['selection','admit']:
                require(proof_args==[('h','Concise.ContactInput.datum')],'changed datum')
            conditions=[v+'='+h for v,h in proof_args]
        else:
            require(kind=='definition' and all(not d.startswith(ns+'anchor_') for d in deps),
                    'definition depends on recovery')
        listing.append([n[len(ns):],k,m+'.lean',line,c.show(conditions),c.show(d[len(ns):] for d in deps if d in changed)])
    for n in sorted(helpers):
        m,line,_=loc[n.split('.match_')[0]]
        listing.append([n[len(ns):],'generated match',m+'.lean',line,'-','-'])
    require([label for label,*_ in groups]==GROUPS,'missing profile')
    for label,total,num,extra in groups:
        queue=[ns+'anchor_'+label]
        seen=set()
        while queue:
            n=queue.pop()
            if n in seen:continue
            seen.add(n)
            queue.extend(data[n][3])
        require(len(seen)==total and len(binders.keys()&seen)==num and 0<=extra<=generated,
                'wrong dependency count '+label)
        short={n.split('.')[-1] for n in seen}
        require(set(USES[label].split())<=short,'missing dependency '+label+
                ' '+repr(set(USES[label].split())-short))
        require(not {'hs_direct_datum','hs_response_exists','shear_exists','Fld'} & short,
                'model dependence '+label)
        if label in ('opposite','level','detect'):
            require(not short&{'anchor_selection','anchor_restore','anchor_return','shear_selection'},
                    'used the final selection to detect the input')
    return data,binders,table(listing)


def applied_inputs(book,binders,data,calls,ns):
    app=dict(book[2])
    other=dict(book[7][0])
    for key in 'selection admit contact limit'.split():
        name=ns+'anchor_'+key
        require(name in app and len(app[name][0])==len(binders[name][1]),'partial result '+name)
    use=ns+'anchor_contact'
    require([key for key,_ in calls]==CALLS,'missing direct applications')
    report=[['caller','theorem','supplied_through','argument','position','type_head']]
    remaining=[]
    for n,(_,args,_) in binders.items():
        for j,(v,p,h,_) in enumerate(args):
            if not p or h.split('.')[-1] not in ['hs_perp_motion','Reproduce']:continue
            if j in app.get(n,[[]])[0] or j in other.get(n,[[]])[0]:continue
            remaining.append((n,j,v,h))
    for key,arity in calls:
        n=ns+key
        require(n in data[use][3] and 1<=arity<=len(binders[n][1]),'missing proof call '+key)
        for name,j,v,h in remaining:
            if n!=name:continue
            require(j<arity,'unapplied input '+key+' '+v)
            report.append(['anchor_contact',key,arity,v,j+1,h])
    want=Counter({'hs_perp_motion':9,'Reproduce':5})
    found=Counter(h.split('.')[-1] for _,_,_,h in remaining)
    require(found==want and len(report)-1==len(remaining),'unaccounted input '+repr(remaining))
    return table(report)


def report(raw,locations,replay):
    stored=gzip.decompress((c.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='36a75fcb88550820fb39c1831d4dfc30cbc0b566e417b448ff1ed2b2e0169979',
            'unexpected register checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('anchor/')}
    for name,value in c.report(stored,before,replay).items():
        require(value==(c.OUT/name).read_bytes(),'unverified prior evidence '+name)
    prev,oldargs,_,_,_,basebook=json.loads(stored)
    old={r[0]:r for r in prev}
    earlier={r[0]:r for r in oldargs}
    rows,args,groups,generated,count,book,calls=json.loads(raw)
    require(len(args)==count,'bad theorem count')
    data,binders,listing=inventory(replay.NS,locations,old,earlier,rows,args,groups,generated)
    # The same frame and every earlier application are checked again.
    main=list(basebook)
    main[4]=main[4][:-2]
    stats,out=c.analyze_book(book,binders,data,main,replay)
    second=dict(book[7][0])
    require(all(second.get(n)==entry for n,entry in basebook[7][0]),'lost a contact application')
    out['direct.tsv']=applied_inputs(book,binders,data,calls,replay.NS)
    out['inventory.tsv']=listing
    sources=[HERE/(m+'.lean') for m in NEW]+[HOOK,Path(__file__).resolve()]
    totals=dict(register_sha256=digest(stored),kernel_sha256=digest(raw),
        files={str(p.relative_to(ROOT)):digest(p.read_bytes()) for p in sources},
        modules=NEW,extra_definitions=2,generated_match_helpers=4,extra_theorems=len(REQUIRES),
        profiles=groups,certificates=book[4],direct_calls=calls,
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
        require((OUT/name).read_bytes()==value,'stale anchor '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified pattern recovery with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments. All 14 remaining motion and reproduction inputs used directly.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

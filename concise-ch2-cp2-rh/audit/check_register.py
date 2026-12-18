"""Audit the full compact-dual inventory on a single recovered model."""
from pathlib import Path
import argparse
import csv
import gzip
import hashlib
import json
import os
import re
import sys
from collections import Counter

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import verify
from verify import require
import check_shear as branches

GROUPS = 'zonal frame calibration nine repeat direction reading early local self lift spin blank step cancel act bare rival shear'.split()
ORDERS = 'ZONAL FRAME CAL NINE REPEAT DIRECTION READING EARLY LOCAL SELF LIFT SPIN BLANK STEP CANCEL ACT BARE RIVAL SHEAR'.split()
NEW = ['RHRegisterInverse', 'RHRegisterReturn', 'RHRegisterContact']
SUPPLIER = 'DatumSuppliers'
OUT = ROOT/'verification'/'register'
DRIVER = ROOT/'audit'/'Everywhere.lean.inc'
CARRY = ROOT/'audit'/'Witnesses.lean.inc'
BOOK = ROOT/'audit'/'BookCheck.lean.inc'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def modules():
    order = list(verify.LOCAL)
    for name in ORDERS:
        order.extend(getattr(branches,name))
    order.extend(NEW)
    require(len(set(order)) == len(order) and set(order) == {p.stem for p in ROOT.glob('*.lean')},
            'missing or overlapping Lean module')
    return order


def local_sources(base, replay):
    order = modules()
    seen = set(base.CHAPTERS) | {'Init','Lean'}
    declarations = replay.locations()
    for group,key in zip(GROUPS,ORDERS,strict=True):
        with (ROOT/'verification'/group/'inventory.tsv').open() as f:
            for row in csv.DictReader(f,delimiter='\t'):
                m,n = row['module'],row['name']
                require(m in getattr(branches,key),'wrong branch for '+m)
                prefix = replay.NS
                if m in ('Directions','RHRepeatTable','RHRepeatReading'):
                    prefix = 'Contact.'
                elif m == 'RHFrameRead':
                    prefix = 'Concise.TransverseLab.Three.'
                elif group == 'nine':
                    prefix += 'Nine.'
                full = prefix+n
                require(full not in declarations, 'duplicate name '+full)
                declarations[full]=(m,0,row['kind'])
    by_module = {}
    for n,(m,_,kind) in declarations.items():
        by_module.setdefault(m,[]).append((n,kind))
    parents = set()
    for m in order:
        s=(ROOT/(m+'.lean')).read_text()
        imports = set(re.findall(r'^import ([\w.]+)$',s,re.M))
        require(imports <= seen, 'unknown imports in '+m+' '+str(imports-seen))
        parents.update(imports)
        seen.add(m)
        if m in NEW:
            names = re.findall(r'^theorem (\w+)',s,re.M)
            require(names and names == re.findall(r'^#print axioms (\w+)$',s,re.M), 'missing axiom check '+m)
            by_module[m]=[(replay.NS+n,'theorem') for n in names]
        rows = [(i,p[1],p[2]) for i,line in enumerate(s.splitlines(),1)
                if (p:=re.match(r'^(?:noncomputable )?(theorem|def|abbrev|inductive) ([\w.]+)',line))]
        actual = by_module.get(m,[])
        require(len(rows)==len(actual),'source coverage '+m+' '+str((len(rows),len(actual))))
        for i,kind,n in rows:
            kind = 'definition' if kind in {'def','abbrev'} else kind
            matches=[name for name,k in actual if k==kind and name.endswith('.'+n)]
            require(len(matches)==1,'ambiguous declaration '+m+' '+n)
            name=matches[0]
            actual.remove((name,kind))
            declarations[name]=(m,i,kind)
    supplement = ROOT/'audit'/(SUPPLIER+'.lean')
    found = re.findall(r'^theorem (\w+)',supplement.read_text(),re.M)
    require(len(found)==8 and found==re.findall(r'^#print axioms (\w+)$',supplement.read_text(),re.M),
            'supplier names')
    for line,text in enumerate(supplement.read_text().splitlines(),1):
        if text.startswith('theorem '):
            full=replay.NS+text.split()[1]
            require(full not in declarations,'duplicate '+full)
            declarations[full]=('audit/'+SUPPLIER,line,'theorem')
    return declarations, [SUPPLIER]+[m for m in order if m not in parents]


def make_driver(base,leaves):
    audit=(base.ROOT/'tools'/'Audit.lean').read_text()
    book=BOOK.read_text()
    extra=DRIVER.read_text()
    def sub(text,old,new):
        require(text.count(old)==1,'unexpected audit code '+old)
        return text.replace(old,new)
    begin=book.index('  for n in input.keys.toArray.qsort Name.lt do')
    end=book.index('  unless whole.size > 1',begin)
    book=book[:begin]+CARRY.read_text()+book[end:]
    book=sub(book,'routes]', 'routes,Json.arr packed,supplement]')
    book=sub(book,'Option (Expr × Expr × Json) := do','Option (Expr × Expr × Json × Array Nat) := do')
    book=sub(book,'toJson used,toJson mapped])','toJson used,toJson mapped],used.map (·.1))')
    # Follow the body of existential tests only on the second presentation.
    # The final exact expression check rules out any change in binding.
    start=book.index('private partial def fit ')
    stop=book.index('private def specializeFrame',start)
    deep=book[start:stop].replace('fit ', 'fitContact ')
    deep=sub(deep,'if a.isForall && b.isForall then',
             'if (a.isForall && b.isForall) || (a.isLambda && b.isLambda) then')
    book=book[:stop]+deep+book[stop:]
    # If a diagonal or motion is encountered before its variables are
    # bound, give it another pass after the structural facts have matched.
    book=sub(book,'''  for j in [nData:frame.size] do
    let f := frame[j]!''','''  let indices := (Array.range frame.size).extract nData frame.size
  let visits := if nData == 9 then indices ++ indices else indices
  for j in visits do
    let f := frame[j]!
    if nData == 9 && s.dst.contains f.x then continue''')
    # Restrict the extra matches to the diagonal presentation. A motion
    # already fixed by another premise may now determine its point arguments.
    book=sub(book, 'if f.dom.getAppFn.isFVar && s.apply a.dom != f.dom then continue',
             '''if f.dom.getAppFn.isFVar && s.apply a.dom != f.dom then
        unless nData == 9 && s.apply a.dom.getAppFn == f.dom.getAppFn do continue''')
    book=sub(book, 'let some m := fit a.dom f.dom s | continue',
             '''let some m := (if nData == 9 && s.apply a.dom == f.dom then some s
                     else if nData == 9 then fitContact a.dom f.dom s\n                     else fit a.dom f.dom s) | continue''')
    book=sub(book,'  let tests :=',extra+'\n  let tests :=')
    book=sub(book,'(j,result,replay)]','(j,result,replay)] ++ complete')
    book=sub(book,'  let slots :=',"""  let broken := Declaration.thmDecl {
    name := `ModularAudit.MissingTranslation, levelParams := levels,
    type := everywhere, value := mkApp4 (mkConst general) z family (mkConst a u) (mkConst a u) }
  match k.addDeclCore 0 broken none with
  | .ok _ => throwError "Accepted a missing application rule"
  | .error _ => IO.println "Incorrect inventory translation rejected"
  let slots :=""")
    marker='open Elab Command in\nrun_cmd do'
    audit=sub(audit,marker,book+'\n'+marker)
    audit=sub(audit,'  let count ← record input checked','  let book ← recordBook input checked\n  let count ← record input checked')
    audit=sub(audit,'toJson generated,toJson count]','toJson generated,toJson count,book]')
    for name in ('roots','groups','audit.json'):
        audit=sub(audit,'"'+name+'"','"register-'+name+'"')
    return ''.join('import '+m+'\n' for m in leaves)+audit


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
        (base.BUILD/'register-roots').write_text('\n'.join(roots))
        (base.BUILD/'register-groups').write_text('\n'.join(
            label+' '+replay.NS+name for label,name in [
                ('coefficient','register_partner'),('inverse','register_inverse'),
                ('ball','register_ball'),('observation','register_reflection'),
                ('recover','register_recover'),('everywhere','register_everywhere')]))
        (base.BUILD/'RegisterCheck.lean').write_text(driver)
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
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','RegisterCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'register-audit.json').read_bytes()
    finally:
        os.close(fd)


def coverage():
    """Compare the theorem types, proof dependency edges and every binder."""
    prior, arguments, ledgers, covered = {}, {}, {}, {}
    base=ROOT/'.build'/'base'
    main=None
    for group in ['base','main','native',*GROUPS]:
        path = base/'verification' if group=='base' else ROOT/'verification'
        if group not in {'base','main'}:
            path /= group
        totals=json.loads((path/'totals.json').read_text())
        raw=gzip.decompress((path/'kernel.json.gz').read_bytes())
        ledgers[group]=digest(raw)
        require(ledgers[group]==totals.get('ledger_sha256',totals.get('kernel_sha256')),
                'unexpected kernel ledger '+group)
        if group in {'native','main'}:
            for n,value in totals['files'].items():
                require(digest((ROOT/n).read_bytes())==value,'changed main source '+n)
                if n.endswith('.lean') and '/' not in n:
                    covered[n[:-5]]=value
        elif group!='base':
            for m,value in totals['sources'].items():
                require(covered.setdefault(m,value)==value,'disagreeing source versions for '+m)
        rows,binders,*rest=json.loads(raw)
        if group=='main':
            main=rest[-1]
        require(len({r[0] for r in rows})==len(rows) and
                len({r[0] for r in binders})==len(binders),'duplicate rows in '+group)
        for entry in rows:
            require(prior.setdefault(entry[0],entry)==entry,'differing kernel records '+entry[0])
        for entry in binders:
            require(arguments.setdefault(entry[0],entry)==entry,'differing binders '+entry[0])
    require(set(covered)==set(modules())-set(NEW),'incomplete prior source manifest')
    for m,value in covered.items():
        require(digest((ROOT/(m+'.lean')).read_bytes())==value,'different module '+m)
    return prior,arguments,ledgers,main


def table(rows):
    return ''.join('\t'.join(map(str,row))+'\n' for row in rows).encode()


def show(values):
    return ','.join(map(str,values)) or '-'


def verify_graph(data,binders,locations,prior,oldbind,ns):
    new={n for n,(m,_,_) in locations.items() if m in NEW or m=='audit/'+SUPPLIER}
    require(set(data)==set(prior)|new and not new.intersection(prior),
            'changes outside new proofs '+str(list(set(data)^ (set(prior)|new))[:3]))
    for name,row in prior.items():
        require(data[name]==row,'changed declaration '+name)
    for name,row in oldbind.items():
        require(binders.get(name)==row,'changed proposition inputs '+name)
    require(set(binders)==set(oldbind)|new,'missing theorem statement')
    require(set(binders)=={n for n,r in data.items() if r[1]=='theorem'},'unrecorded theorem')
    for n,(module,line,kind) in locations.items():
        require(line>0 and data[n][1]==kind,'wrong source kind '+n)
    for n,(_,kind,_,deps,tydeps) in data.items():
        require(kind in ('definition','inductive','theorem','constructor','recursor') and
                not n.startswith(('Mathlib','Drk','sorryAx')) and
                n not in ('Classical.choice','propext','Quot.sound'),'forbidden '+n)
        require(set(tydeps)<=set(deps) and all(d in data for d in deps),'missing dependency '+n)
    expected={
        'register_partner':'w k l bx by\' xn kc',
        'register_compact':'w k l bx by\' xn la',
        'register_inverse':'w k l bx by\' xn kc la',
        'register_ball':'w k l',
        'register_reflection':'h',
        'register_recover':'d ej sep ax k l path record',
        'register_everywhere':'p derive',
        'register_contact':'apply s pin',
    }
    require({ns+k for k in expected}=={n for n in new if locations[n][0] in NEW},'wrong register inventory')
    for name,want in expected.items():
        props=[v for v,p,_,_ in binders[ns+name][1] if p]
        require(props==want.split(),'unexpected inputs '+name+' '+repr(props))


def compare_claims(ns,binders):
    """Keep internal comparisons distinct from historical status."""
    def read(name):
        with (ROOT/'scope'/(name+'.tsv')).open() as f:
            return list(csv.DictReader(f,delimiter='\t'))
    items={r['key']:r for r in read('items')}
    main,zone,joined=read('internal'),read('zonal'),read('register')
    for row in main:
        require(row['theorem'] in binders,'missing original comparison '+row['theorem'])
    for row in zone+joined:
        require(row['key'] in items,'unindexed manuscript entry')
        for name in row['theorems'].split(','):
            require(ns+name in binders,'unproved internal comparison '+name)
    require({r['key'] for r in joined}=={'37','309','331'},'register item coverage')
    counts=[Counter(r['key'] for r in ledger) for ledger in [main,zone,joined]]
    rows=[['key','id','category','title','original','zonal','register','internal_comparison','exact_source_status']]
    for key,row in items.items():
        vals=[c[key] for c in counts]
        rows.append([key,row['id'],row['category'],row['title'],*vals,
                     'mapped' if any(vals) else 'unmapped',row['new_exact_source_status']])
    named={k for k,r in items.items() if r['category']=='assertion'}
    seen=set.union(*(set(c) for c in counts))
    return table(rows),dict(named_assertions=len(named),mapped=len(named&seen),
                            unmapped=len(named-seen),new_items=sorted(set(counts[2])-set(counts[0])-set(counts[1])))


def contact_applications(supplement,binders,applied):
    """Keep the applications on the two presentations distinct."""
    more,carried,face=supplement
    second=dict(more)
    require(len(more)==len(second)>0 and second.keys()<=binders.keys(),
            'invalid contact application set')
    require([n for n,h in face[:9]]=='X Q e o f R N K L'.split() and
            [h.split('.')[-1] for n,h in face[9:]]==
            ('forall other Origin hs_perp_motion other Slide other WholeReading Reproduce '
             'DirectionTests forall forall other Not Not Not forall forall forall Reversible '
             'hs_frame_base hs_axis_closure rax_solution DistinctAxis datum Same Same And Or And').split(),
            'unexpected contact presentation')
    slot_names=['X','Links L','e','o','f','R','N','K','L','symmetry','Q e e','Origin Q o',
                'perpendicular motion','R f e','slide','N o e','whole readings','reproduction',
                'direction tests','coverage','separation','Q f f','live e','live f','off axis',
                'shear comparison','point law','opposite diagonal','reversible sum',
                'frame base','axis closure','solution','distinct axis','datum',
                'f silent along e','e silent along f','entry return and shear','point or off diagonal',
                'separation and motion']
    require(len(face)==len(slot_names),'contact slots')
    witness={}
    for n,i in carried:
        require(n in second and i in second[n][2] and i>=9,'unknown contact witness')
        witness.setdefault(n,[]).append(i)
    endpoint=[['theorem','fixed','supplied','remaining_data','remaining_propositions','witnesses']]
    occurrence=[['theorem','binder','name','head','original_slot','contact_slot','contact_fact']]
    by_head={}
    metrics=Counter()
    for n,(_,args,_) in sorted(binders.items()):
        fixed,used,mapped=second.get(n,([],[],[]))
        other,_,js=applied.get(n,([],[],[]))
        a,b=dict(zip(other,js)),dict(zip(fixed,mapped))
        require(fixed==sorted(set(fixed)) and len(fixed)==len(mapped)==len(set(mapped))
                and all(0<=i<len(args) for i in fixed) and all(0<=j<len(face) for j in mapped)
                and sorted(used)==[[i,j-9] for i,j in b.items() if j>=9],
                'invalid contact correspondence '+n)
        gains=set()
        left=[]
        free=[]
        for i,(v,p,h,_) in enumerate(args):
            if i in b:
                require(p==(b[i]>=9) and h==face[b[i]][1],'mismatched positive slot '+n)
            if not p:
                if i not in b:free.append(i+1)
                continue
            if i not in b:left.append(i+1)
            if i in b and i not in a:gains.add(i)
            by_head.setdefault(h,Counter())[(i in a,i in b)]+=1
            occurrence.append([n,i+1,v,h,a.get(i,'-'),b.get(i,'-'),
                               slot_names[b[i]] if i in b else '-'])
        if n in second:
            require(gains,'no additional proof arguments supplied '+n)
            metrics['additional_applications']+=1
            metrics['additional_input_occurrences']+=len(gains)
            metrics['contact_proof_arguments']+=len(used)
            metrics['without_prop_inputs_on_contact']+=int(not left)
            metrics['fully_applied_on_contact']+=int(not left and not free)
            metrics['contact_only_applications']+=int(n not in applied)
            endpoint.append([n,show(str(i+1)+'='+str(j) for i,j in b.items() if j<9),
                             show(str(i+1)+'='+str(j) for i,j in b.items() if j>=9),
                             show(free),show(left),show(witness.get(n,[]))])
        metrics['free_on_both']+=sum(
            i not in a and i not in b and p for i,(_,p,_,_) in enumerate(args))
        metrics['some_complete_application']+=int(
            bool(used) and not left or n in applied and all(i in a or not p for i,(_,p,_,_) in enumerate(args)))
        metrics['some_application']+=int(n in applied or n in second)
    heads=[['head','occurrences','original_only','contact_only','both','neither']]
    for name,counts in sorted(by_head.items()):
        heads.append([name,sum(counts.values()),counts[True,False],counts[False,True],
                      counts[True,True],counts[False,False]])
    metrics['contact_dependent_witnesses']=len(carried)
    return dict(metrics),{
        'contact.tsv':table(endpoint),'contact-slots.tsv':table([['slot','name','head']]+
            [[i,n,face[i][1]] for i,n in enumerate(slot_names)]),
        'heads.tsv':table(heads),'occurrences.tsv':table(occurrence)}


def analyze_book(book,binders,data,main,replay):
    size,num_levels,entries,slots,tests,paths,packed,supplement=book
    require(tests==main[4]+['ModularAudit.InputsFromRoster','ModularAudit.AllInputs'] and
            len(tests)==15 and slots==main[3], 'different proof tests or frame')
    applied=dict(entries)
    require(size==len(binders) and len(entries)==len(applied) and
            applied.keys()<=binders.keys(),'bad application inventory')
    for n,info in main[2]:
        require(applied.get(n)==info,'lost or changed earlier specialization '+n)
    # Two packed flag-plane types themselves contain theorem constants.
    # They are projected to construct the types, independently of applying
    # the theorems with matched frame arguments.
    typed={d for n,_ in packed for d in data[n][4] if d in binders and d not in applied}
    require(typed=={'And.left',replay.STATE+'FactorGeometry.spine',replay.STATE+'PlaneTests.geometry'},
            'changed proof projections in result types')
    more,carried,face=supplement
    projected=dict.fromkeys(set(applied)|typed|set(dict(more))|{replay.NS+'register_contact'})
    routes=replay.projection_paths(binders,projected,paths)
    require(len(packed)==len({(n,index) for n,index in packed}),'duplicate witness')
    require(Counter(index for _,index in packed)==Counter({74:74,65:2})
            and len({n for n,_ in packed})==76,'missing dependent result witnesses')
    carried={}
    for n,index in packed:
        require(n in applied and 19<=index<=78 and index in applied[n][2],
                'unmatched proof-dependent result '+n)
        carried.setdefault(n,[]).append(index)
    applied_rows=[['theorem','applied_parameters','supplied_propositions','remaining_parameters',
                   'remaining_propositions','packed_proof_slots']]
    prop_rows=[['theorem','binder','name','head','frame_slot','frame_fact']]
    slot_rows=[['slot','name','head']]
    descriptions={18:'Spine R a b c',23:'Origin Q o',26:'H e i',28:'M o e',
                  30:'compact table',31:'partner table',42:'D f e',43:'symmetry of Q',54:'Origin R c'}
    for j,(name,hd) in enumerate(slots):
        if name=='a' and j>=18:
            name=hd.split('.')[-1]
        slot_rows.append([j,descriptions.get(j,name),hd])
    stats=Counter()
    datum=[]
    for n,(_,args,_) in sorted(binders.items()):
        fixed,used,mapped=applied.get(n,([],[],[]))
        require(fixed==sorted(set(fixed)) and len(mapped)==len(set(mapped))==len(fixed)
                and all(0<=a<len(args) for a in fixed) and all(0<=j<len(slots) for j in mapped),
                'bad binder map '+n)
        assign=dict(zip(fixed,mapped))
        require(sorted(used)==[[i,j-18] for i,j in assign.items() if 18<=j<=78] and
                bool(used)==(n in applied),'wrong premise positions '+n)
        ps,hs,free,left=[],[],[],[]
        for i,(v,prop,head,_) in enumerate(args):
            key=str(i+1)+'.'+v
            if i in assign:
                j=assign[i]
                require(prop==(18<=j<=78) and slots[j][1]==head,
                        'wrong binder sort or predicate '+n+' '+key)
                (hs if prop else ps).append(key+'='+str(j))
            else:
                (left if prop else free).append(key)
            if prop:
                prop_rows.append([n,i+1,v,head,assign.get(i,'-'),
                                  slot_rows[1+assign[i]][1] if i in assign else '-'])
                if head=='Concise.ContactInput.datum':
                    require(assign.get(i)==19,'unapplied original datum '+n)
                    datum.append(n)
        stats['binders']+=len(args)
        stats['supplied_propositions']+=len(hs)
        stats['remaining_propositions']+=len(left)
        stats['theorems_without_proposition_inputs']+=int(not hs and not left)
        stats['theorems_without_binders']+=int(not args)
        stats['specialized_without_proposition_inputs_left']+=int(bool(hs) and not left)
        stats['fully_applied']+=int(bool(hs) and not left and not free)
        stats['theorems_with_remaining_propositions']+=int(bool(left))
        applied_rows.append([n,show(ps),show(hs),show(free),show(left),show(carried.get(n,[]))])
    stats=dict(stats)
    stats.update(type_projections=sorted(typed),projected_for_application=len(projected),specialized=len(applied),proposition_inputs=len(prop_rows)-1,
                 datum_occurrences=len(datum),datum_theorems=len(set(datum)),
                 dependent_witnesses=len(packed),dependent_conclusions=len(carried),
                 universe_parameters=num_levels)
    require(stats['supplied_propositions']+stats['remaining_propositions']==stats['proposition_inputs'],
            'incomplete premise accounting')
    for key in ['shear_selection','shear_equation','shear_units','register_ball','register_reflection']:
        n=replay.NS+key
        require(n in applied and len(applied[n][0])==len(binders[n][1]),'incomplete application '+key)
    contact=dict(more)
    for key in ('actions adjoints available common cubic cycle direction equivalences '
                'faces needed off opposite point_cycle rank tables').split():
        n=replay.NS+'shear_'+key
        require(n in contact and len(contact[n][0])==len(binders[n][1]),
                'incomplete contact application '+key)
    metrics,tables=contact_applications(supplement,binders,applied)
    require(metrics['additional_input_occurrences']+metrics['free_on_both']==stats['remaining_propositions'],
            'contact count mismatch')
    return {**stats,**metrics},{**tables,'applications.tsv':table(applied_rows),'propositions.tsv':table(prop_rows),
                        'frame.tsv':table(slot_rows),'projections.tsv':routes.encode()}


def report(raw,locations,replay):
    prior,oldbind,ledgers,main=coverage()
    rows,args,groups,extra,count,book=json.loads(raw)
    data={r[0]:r for r in rows}
    binders={b[0]:b for b in args}
    require(len(rows)==len(data) and len(args)==len(binders)==count,'incomplete replay')
    ns=replay.NS
    verify_graph(data,binders,locations,prior,oldbind,ns)
    stats,outputs=analyze_book(book,binders,data,main,replay)
    def used(key):
        todo=[ns+key]
        seen=set()
        while todo:
            n=todo.pop()
            if n in seen: continue
            seen.add(n)
            todo.extend(data[n][3])
        return seen
    labels=['coefficient','inverse','ball','observation','recover','everywhere']
    require([r[0] for r in groups]==labels,'incomplete dependency profiles')
    for (label,total,proofs,recursors),name in zip(groups,
            ['partner','inverse','ball','reflection','recover','everywhere'],strict=True):
        reachable=used('register_'+name)
        require(len(reachable)==total and len(reachable & binders.keys())==proofs
                and 0<=recursors<=extra,'invalid dependency profile '+label)
    dependencies={
        'partner':'hs_opposite_cells partner_factor',
        'compact':'hs_opposite_back register_partner',
        'inverse':'act_reciprocal register_partner act_cell',
        'ball':'register_compact register_inverse chart_example',
        'reflection':'shear_equation shear_selection register_ball hs_member_rule',
        'recover':'hs_course_read hs_member_read hs_row_pull hs_shared_recover',
        'everywhere':'register_recover registers_from_datum hs_after_reply',
        'contact':'shear_rank shear_comparison hs_exact_decode early_intrinsic_reversible',
    }
    for name,deps in dependencies.items():
        seen=used('register_'+name)
        short={n.split('.')[-1] for n in seen}
        require(set(deps.split())<=short,'missing proof step in '+name)
        require(not short & {'hs_direct_datum','Fld','hs_response_exists'},'model dependence in '+name)
        if name=='recover':
            require(not short & {'register_everywhere','registers_from_datum','model_book',
                                 'hs_member_write','hs_occupied'},'circular readback')
    inventory=[['name','kind','file','line','proposition_inputs','dependencies','in_previous_ledger']]
    for n,(_,k,_,ds,_) in sorted(data.items()):
        m,i,_=locations.get(n,('-',0,None))
        ps=sum(a[1] for a in binders[n][1]) if n in binders else '-'
        inventory.append([n,k,m+'.lean' if m!='-' else '-',i or '-',ps,len(ds),int(n in prior)])
    outputs['claims.tsv'],comparisons=compare_claims(ns,binders)
    indices=[ROOT/'scope'/(n+'.tsv') for n in ['items','internal','zonal','register']]
    sources=sorted(indices+[ROOT/(m+'.lean') for m in modules()]+[BOOK,DRIVER,CARRY,ROOT/'audit'/(SUPPLIER+'.lean'),Path(__file__).resolve()])
    totals=dict(comparisons=comparisons,checkpoint=verify.BASE,top_level_modules=len(modules()),supplementary_modules=1,source_declarations=len(locations),
        source_theorems=sum(k=='theorem' for m,i,k in locations.values()),
        prior_declarations=len(prior), prior_theorems=len(oldbind), declarations=len(rows),
        additional_recursors=extra,replayed_theorems=count,kind_counts=dict(Counter(r[1] for r in rows)),
        profiles=groups, kernel_sha256=digest(raw), prior_kernel_sha256=ledgers, certificates=book[4],
        sources={str(f.relative_to(ROOT)):digest(f.read_bytes()) for f in sources},**stats)
    outputs.update({'inventory.tsv':table(inventory),
                    'totals.json':(json.dumps(totals,indent=2,sort_keys=True)+'\n').encode()})
    return outputs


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
        require((OUT/name).read_bytes()==value,'stale register '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Joint verification:',totals['replayed_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'distinct supplied proposition inputs.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

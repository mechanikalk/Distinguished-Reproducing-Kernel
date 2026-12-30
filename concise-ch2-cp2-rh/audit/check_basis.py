"""Replay the complete register with the zonal recurrence, basis and product proofs."""
from pathlib import Path
import argparse
import gzip
import csv
import io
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
import check_shared as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

HERE = ROOT/'basis'
OUT = ROOT/'verification'/'basis'
NEW = ['RHBasis'+k for k in (
    'Core Entry SumRational Sum SumClear Remainder Reduce Solve Order Product ProductOrder '
    'ProductSpike ProductEval ProductTop ProductLeading AdjacentScale AdjacentStep Adjacent AdjacentTriple '
    'Eval Exchange Pad Value Degrees Weights Point Signed ProductLaw Algebra Factors Double Swing Scalar '
    'Cancel Successor Rows Recurrence Closure').split()]
GROUPS = ('pivot solve sum_clear product_eval value_response degrees weights signed product_law algebra '
          'adjacent_triple factors scalar cancel successor rows recurrence recover select datum exists').split()


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    require(set(NEW)=={p.stem for p in HERE.glob('*.lean')},'unexpected basis module')
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+prior.NEW)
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
                loc[ident]=('basis/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+[NEW[-1]]


def make_driver(base,leaves):
    driver=prior.make_driver(base,leaves).replace('"shared-', '"basis-')
    old='[`shared_criterion,`shared_mark,`shared_datum,`shared_select]'
    test='if k == `shared_select then'
    require(driver.count(old)==1 and driver.count(test)==1,'prior grammar changed')
    return driver.replace(old,old[:-1]+',`basis_select]').replace(
        test,'if k == `shared_select || k == `basis_select then').replace(
        'Checked {defs.length} point definitions, three right-hand sides and selection input',
        'Checked {defs.length} point definitions and three equivalences with selection inputs')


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
        (base.BUILD/'basis-roots').write_text('\n'.join(roots))
        (base.BUILD/'basis-groups').write_text('\n'.join(
            label+' '+replay.NS+'basis_'+label for label in GROUPS))
        (base.BUILD/'BasisCheck.lean').write_text(driver)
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
        for layer in (anchor,row,packet,polar,gauge,recovery,incidence,inward,prior):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        base.ROOT=HERE
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','BasisCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'basis-audit.json').read_bytes()
    finally:
        os.close(fd)

DEFS = ['BasisAlgebra', 'BasisBalance', 'BasisEntry', 'BasisEval', 'BasisExpansion', 'BasisExtend',
 'BasisProduct', 'BasisProductCell', 'BasisProductLaw', 'BasisProductTerm', 'BasisRead',
 'BasisRecurrence', 'BasisRemainder', 'BasisScaled', 'BasisSolve', 'BasisValue', 'BasisVector',
 'BasisZonal']
REQUIRES = {'above': 'w pin hi outside read',
 'adjacent': 'w pin hm mn hj jd nj ps high low dx',
 'adjacent_cancel': 'w nu rd rs st dt ux uy pa qb dx',
 'adjacent_gap': 'w first second ij nm jd js ds',
 'adjacent_lower': 'w pin hl lm mn hi ij jk jd td prod dp low prev ux pc',
 'adjacent_next': 'w pin hm mn hi ij jd nj ps ri prevHigh prevLow high low ra pb dx',
 'adjacent_raw': 'w label step jk nm jd js ds prod ga ub',
 'adjacent_triple': 'w pin hl lm mn hi ij jk jd ns td sh prod sa db dp high mid low prev ux uy uz ac bc '
                    'pc',
 'adjacent_upper': 'w pin hm mn hi ij jk ns sh prod sa high prev ux ac',
 'algebra': "w pin k' l'",
 'cancel': "w nu ux uy uz ac bc pc neg aa bb cp du ik jl ax by' cz dc rt",
 'column': 'w pin hn indices',
 'constant': 'w bal mn nr ar bn cm',
 'cross': 'w ux ax ur',
 'datum': '',
 'degrees': 'w pin left right target ha hb ab exp hj',
 'double': 'w jd ns jk jv db ju ng nh hh pq qb pj hv bb uu bz',
 'entry_rational': 'w hn read',
 'entry_total': 'w pin hn hj',
 'entry_unique': 'w pin hn x y',
 'eval_axis': 'w s ev',
 'eval_total': 'w s idx vec rx',
 'eval_unique': 'w pin s idx vec rx ev alt',
 'exists': '',
 'expansion_eval': 'w pin s idx exp ev',
 'extend': 'w pin hn sum lower fresh vec cy pivot ad ra rem',
 'extend_entry': 'fresh hi',
 'extend_vector': 'fresh vec ha',
 'factors': 'w hm mn nr',
 'first': 'w pin seg',
 'interval': 'w pin ha ab old seg',
 'lower_zero': 'w pin hn sum lower vec',
 'mix_unique': 'w pin target vec rx one two',
 'move': 'w pin s t eq exp',
 'negatives': 'w xa yb zc ac bd xz it',
 'offset': "w jd ns nh cg ac pj hm cd as'",
 'pad': 'w pin hn nm small big rx ev',
 'pivot': 'w pin hn read',
 'point': 'w pin left right target ha hb ab exp rx one two uv',
 'product_band': 'w pin left right ha hb ab',
 'product_beyond': 'w left right ab outside',
 'product_cell': 'w pin va vb hi',
 'product_corner': 'w pin ha hb ia jb ij ab',
 'product_eval': 'w pin left right target ab rx one two uv',
 'product_exchange': 'w pin left right target grid',
 'product_fold': 'w pin sum va',
 'product_grid': 'w pin left right target ab rx one two uv',
 'product_law': 'w pin left right target ha hb ab',
 'product_leading': 'w pin left right target ha hb ab exp',
 'product_order': "w pin left right left' right' li rj prod",
 'product_pivot': 'w pin target hc vec weight pivot read',
 'product_spike': 'w pin target rx ij hk ia jb pi qj ap bq mn',
 'product_swap': 'w pin left right vb prod',
 'product_top': 'w pin left right ha hb ab ua vb uv',
 'product_unmul': 'w sum rp hv step',
 'product_vector': 'w pin left right va vb',
 'product_within': 'w ia jb ij ab',
 'read_unique': 'w pin sum indices vec x y',
 'recover': 's pin',
 'recurrence': 'w pin',
 'reduce': 'w pin hn sum lower vec exp cy pivot ad',
 'remainder': 'w pin hn indices vec ra',
 'reorder': 'w pin s t eq solve',
 'rows': 'w pin hl lm mn nr bal ha hb hc hd a',
 'scalar': 'w bal jd ns jk td sh ju sa db dp aa bb cp du bd',
 'scaled_axis': 'w hn first',
 'scaled_step': 'w pin hn hi ij jk nm jd js ds prod first second ga ub',
 'scaled_total': 'w pin hn hj',
 'scaled_unique': 'w pin hn first second',
 'scaled_zero': 'w pin hn nm first',
 'segment': 'w pin hn',
 'select': 'h',
 'sides': 'w mn nr nl nv ng nh rl mv',
 'signed': 'w pin left right target ha hb ab exp read',
 'solve': 'w pin hn seg',
 'solve_step': 'w pin hn sum lower fresh prev',
 'square': 'w jd ns jk db nn ju nj',
 'successor': "w pin hl lm mn bal hi ij high mid low prev ax by' cz dc rt",
 'sum_clear': 'w pin s vec expansion',
 'sum_common': 'w s vec',
 'sum_div': 'w hd nd hn prod',
 'sum_extract': 'w s hj col',
 'sum_map': 'w s x map',
 'sum_rational': 'w s rat x',
 'sum_same': 'w pin s t eq x',
 'sum_scale': 'w pin hd vec',
 'sum_spike': 'w s hi entry',
 'swap': 'w pin left right ha exp',
 'swing': 'w jd ns jk jv db ju ng nh hh pq qb qq pj hm xv du bb',
 'transfer': "w pin left right target left' right' target' exp",
 'value_at': 'w pin hn nm seg rx',
 'value_response': "w pin k' l' hn rl law deg seg rx",
 'value_total': 'w pin hn rx',
 'weights': "w pin left right target ha hb ab exp left' right' target' other a",
 'zonal_at': 'w pin read',
 'zonal_total': 'w pin hn read'}
USES = {
    'pivot':'zcoeff_support',
    'solve':'basis_solve_step basis_pivot basis_reorder basis_interval',
    'sum_clear':'basis_sum_common basis_sum_scale index_mul',
    'product_eval':'basis_product_grid basis_product_exchange basis_product_unmul',
    'value_response':'basis_value_at zresponse_unique zresponse_degree',
    'degrees':'basis_product_beyond basis_lower_zero basis_read_unique',
    'weights':'basis_transfer basis_product_order basis_solve',
    'signed':'basis_point basis_zonal_at basis_zonal_total basis_mix_unique',
    'product_law':'basis_weights basis_swap basis_signed basis_sum_clear basis_degrees basis_product_leading',
    'algebra':'basis_product_law basis_segment basis_value_response hs_affine_compact hs_affine_ball',
    'adjacent_triple':'basis_adjacent_upper basis_adjacent_lower basis_scaled_step',
    'factors':'basis_sides count_mul raq_medial',
    'scalar':'basis_swing basis_square basis_offset',
    'cancel':'basis_negatives basis_cross am_cancel',
    'successor':'basis_cancel basis_adjacent_triple basis_scalar roc_live',
    'rows':'basis_constant basis_successor basis_scaled_total basis_scaled_zero',
    'recurrence':'zonal_first basis_rows basis_factors zcoeff_cut',
    'recover':'basis_recurrence basis_algebra zonal_bands zonal_geometry zonal_symbol zcoeff_factor_iff hs_group_duality hs_member_rule',
    'select':'basis_recover shared_select shared_mark',
    'datum':'basis_select shared_datum hs_member_read',
    'exists':'hs_direct_datum basis_datum'
}


def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.startswith('basis/')}
    wanted={ns+'basis_'+name for name in REQUIRES}
    require(changed==wanted|{ns+k for k in DEFS} and not changed & old.keys(),'module scope')
    require(len(rows)==len(data) and data.keys()==old.keys()|changed,'missing or extra declaration')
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
            key=n[len(ns+'basis_'):]
            proof_args=[(v,h) for v,p,h,_ in binders[n][1] if p]
            require([v for v,h in proof_args]==REQUIRES[key].split(),'wrong assumptions '+n+repr(proof_args))
            conditions=[v+'='+h for v,h in proof_args]
        else:
            require(kind=='definition','unexpected proposition '+n)
        listing.append([n[len(ns):],k,m+'.lean',line,
            c.show(conditions),c.show(d[len(ns):] for d in deps if d in changed)])
    require([label for label,*_ in groups]==GROUPS and set(GROUPS)==set(USES),'missing profile')
    for label,total,num,extra in groups:
        seen=set()
        todo=[ns+'basis_'+label]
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
        if label not in ('recover','select','datum','exists'):
            require(not {'hs_member','datum','hs_direct_datum','basis_datum','basis_exists'} & short,
                    'polynomial result depends on membership or a model '+label)
        if label in ('select','datum','exists'):
            # Only the converse and the closed model follow the selection proof.
            later={'select': ('datum','exists'), 'datum': ('exists',), 'exists': ()}
            expected=wanted-{ns+'basis_'+k for k in later[label]}
            require(wanted & seen==expected,'basis proof dependency mismatch '+label+
                    ' '+repr(sorted(expected ^ (wanted & seen))))
    return data,binders,table(listing)



MAP = ROOT/'scope'/'basis.tsv'
DEFINITIONS = {
    '58': ('CDI:signed-radial-casimir-operator:definition:signed-radial-band-functions',
           'zonal_symbol,zonal_geometry,zcoeff_factor_iff,basis_value_at,basis_zonal_at,basis_algebra,basis_recover'),
    '61': ('CDI:signed-zonal-band-kernels:definition:signed-zonal-band-polynomial',
           'zcoeff_factor_iff,zcoeff_support,basis_value_response,basis_zonal_at,basis_zonal_total,basis_algebra,basis_recover'),
}
ITEMS = {
    '69': ('three-term-zonal-recurrence',
           'factors,scalar,constant,cancel,successor,rows,recurrence,recover,select'),
    '70': ('polynomial-basis',
           'entry_total,entry_unique,above,pivot,solve_step,solve,segment,value_response,algebra,select'),
    '71': ('zonal-product-closure',
           'degrees,weights,swap,product_leading,value_at,expansion_eval,point,signed,product_law,algebra,select'),
    '72': ('denominator-cleared-product-algebra',
           'sum_common,sum_scale,sum_clear,product_law,algebra,select'),
}

def compare_claims(ns,binders):
    old,stats=gauge.compare_claims(ns,binders)
    require(old==(prior.OUT/'claims.tsv').read_bytes(),'earlier comparison changed')
    with MAP.open() as f:
        links=list(csv.DictReader(f,delimiter='\t'))
    mapping={r['key']:r for r in links}
    require(len(links)==len(mapping) and mapping.keys()==ITEMS.keys()|DEFINITIONS.keys(),'changed basis scope')
    for key,row in mapping.items():
        if key in DEFINITIONS:
            kind='definition'
            names=DEFINITIONS[key][1].split(',')
        else:
            kind='internal'
            names=['basis_'+n for n in ITEMS[key][1].split(',')]
        require(row['comparison']==kind and row['theorems'].split(',')==names and
                row['boundary'] and row['internal_result'],'incomplete basis comparison '+key)
        for n in names:
            require(ns+n in binders,'missing mapped theorem '+n)
    src=list(csv.DictReader(io.StringIO(old.decode()),delimiter='\t'))
    rows=[list(src[0])[:-2]+['basis','internal_comparison','exact_source_status']]
    new={}
    for entry in src:
        key=entry['key']
        if key in DEFINITIONS:
            require(entry['id']==DEFINITIONS[key][0] and entry['category']=='definition' and
                    entry['internal_comparison']=='unmapped' and entry['exact_source_status']=='not-assessed',
                    'wrong manuscript definition '+key)
            entry['internal_comparison']='mapped'
        if key in ITEMS:
            require(entry['id'].startswith('CDI:zonal-band-polynomial-algebra:') and
                    entry['id'].endswith(':'+ITEMS[key][0]) and entry['category']=='assertion' and
                    entry['internal_comparison']=='unmapped' and entry['exact_source_status']=='not-assessed',
                    'wrong manuscript entry '+key)
            new[key]=mapping[key]['comparison']
            entry['internal_comparison']='mapped'
        rows.append(list(entry.values())[:-2]+[mapping[key]['comparison'] if key in mapping else '-',entry['internal_comparison'],
                                                entry['exact_source_status']])
    count=Counter(r['internal_comparison'] for r in src if r['category']=='assertion')
    require(new.keys()==ITEMS.keys() and count=={'mapped':stats['mapped']+len(new),
            'unmapped':stats['unmapped']-len(new)},'wrong basis coverage')
    return table(rows),dict(count,named_assertions=stats['named_assertions'],new_items=new,definition_links=sorted(DEFINITIONS))



def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='927d4aa9d5ddfc22b833095776ebef785c8d469229aa9adf69da3e65b3f0347e',
            'unexpected shared checkpoint')
    before={n:item for n,item in locations.items() if not item[0].startswith('basis/')}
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
    out['claims.tsv'],scope=compare_claims(replay.NS,binders)
    sources=[HERE/(m+'.lean') for m in NEW]+[ROOT/'audit'/'PointSyntax.lean.inc',MAP,Path(__file__).resolve()]
    totals=dict(shared_sha256=digest(stored),kernel_sha256=digest(raw),
        files={str(p.relative_to(ROOT)):digest(p.read_bytes()) for p in sources},
        modules=NEW,extra_definitions=len(DEFS),generated_match_helpers=0,extra_theorems=len(REQUIRES),
        point_formulas=prior.POINT+['Contact.A','Contact.Agree','Contact.Row'],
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
        require((OUT/name).read_bytes()==value,'stale basis '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified recurrence and polynomial proofs with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

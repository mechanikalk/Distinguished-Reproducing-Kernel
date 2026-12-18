"""Audit dual frames and stability on the two selected kernels."""
from pathlib import Path
import argparse
import csv
import io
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
import check_silence as silence
import check_exact as exact
import check_probe as probe
import check_live as live
import check_sample as sample
import check_report as report_stage
import check_reach as reach_stage
import check_single as single_stage
import check_pivot as pivot_stage
import check_weave as weave_stage
import check_reread as reread_stage
import check_finish as finish_stage
import check_table as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

OUT = ROOT/'verification'/'frames'
LAYERS = {
    'biorthogonal':['RHBi'+k for k in 'Span Witness Separate Unique Sum Expand Read Product Frame Laws Example Closure'.split()],
    'stability':['RHStability'+k for k in 'Weight Union Residual Cycles Transport Closure'.split()]
}
SOURCE = {m:d for d,ms in LAYERS.items() for m in ms}
NEW = list(SOURCE)


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    for folder,mods in LAYERS.items():
        require(set(mods)=={p.stem for p in (ROOT/folder).glob('*.lean')},'module set '+folder)
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+shared.NEW+basis.NEW+normalize.NEW+echo.NEW+diagonal.NEW+corner.NEW+silence.NEW+exact.NEW+probe.NEW+live.NEW+sample.NEW+report_stage.NEW+reach_stage.NEW+single_stage.NEW+pivot_stage.NEW+weave_stage.NEW+reread_stage.NEW+finish_stage.NEW+prior.NEW)
    for name in NEW:
        src=(ROOT/SOURCE[name]/(name+'.lean')).read_text()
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
                loc[ident]=(SOURCE[name]+'/'+name,i,'definition' if kind=='def' else kind)
                decls.append(n)
        require(decls and decls==re.findall(r'^#print axioms (\w+)$',src,re.M),'axiom checks '+name)
        require(not re.search(r'\b(axiom|sorry|admitAx|unsafe|opaque)\b',src),'invalid declaration')
    return loc,leaves+['RHStabilityClosure']


def make_driver(base,leaves):
    return prior.make_driver(base,leaves).replace('"table-', '"frames-')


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
        (base.BUILD/'frames-roots').write_text('\n'.join(roots))
        (base.BUILD/'frames-groups').write_text('\n'.join(
            label+' '+replay.NS+label for label in GROUPS))
        (base.BUILD/'FramesCheck.lean').write_text(driver)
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
        for layer in (anchor,row,packet,polar,gauge,recovery,incidence,inward,shared,basis,normalize,echo,diagonal,corner,silence,exact,probe,live,sample,report_stage,reach_stage,single_stage,pivot_stage,weave_stage,reread_stage,finish_stage,prior):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.ROOT=ROOT/SOURCE[m]
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','FramesCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'frames-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = ["BiIndependent","BiDual","BiInverse","BiTerm","BiLaws","BiGeometry","StabilityDiagonal","StabilityTriple","StabilityLocal","StabilityRestriction","StabilityTransport"]
# Outer proposition binders include implications in theorem conclusions.
REQUIRES = {
    "bi_col": "hi",
    "bi_sub": "ij ha",
    "bi_scale": "ha m",
    "bi_add": "ha hb s t",
    "bi_axis": "w ry ha",
    "bi_diff": "w ha ab uv hc",
    "bi_probe": "w sum ry ra",
    "bi_unit": "w sum ry nr ha nz",
    "bi_remove": "w ha hc ra cb",
    "bi_separate": "w sum ry nr ind part sub ha out",
    "bi_delete": "sum hi",
    "bi_exists": "w sum ry nr ind hi",
    "bi_cases": "sum hi hj",
    "bi_unique": "w sum ry nr hi da db",
    "bi_single": "w sum ry nr hi hj a b",
    "bi_hermitian": "w sum ry nr hi hj a b",
    "bi_relabel": "w sum hi h map xy",
    "bi_sum_scale": "w sum hi h ax step",
    "bi_sum_add": "w sum hi left right add",
    "bi_spike": "w sum hi entry zero",
    "bi_expand": "w sum ry nr total hi ha zero scale add move",
    "bi_coordinates": "w sum ry nr total hi ha",
    "bi_evaluate": "w sum single rb p q r",
    "bi_pair_total": "w ry total hi hj",
    "bi_axis_entry": "w h",
    "bi_left": "w sum ry nr total hi hj ha",
    "bi_right": "w sum ry nr total hi hj ha",
    "bi_identity": "w pin sum ry nr total hi hj",
    "bi_iff": "w sum ry nr",
    "bi_formula": "w sum ry nr total hi ha",
    "bi_products": "w sum ry nr total hi hj",
    "bi_laws": "w sum ry nr ind",
    "bi_domain": "w sum ry nr",
    "bi_faces": "w sum ry",
    "bi_example": "w",
    "bi_geometry": "w",
    "bi_member": "sol",
    "bi_table": "h",
    "bi_select": "h",
    "bi_model": "",
    "locality_zero": "w",
    "locality_complement": "w sum tot",
    "locality_all": "w",
    "locality_opposite": "w",
    "locality_union": "w",
    "locality_reverse": "w pin l' h ab",
    "locality_norm": "w pin l'",
    "locality_diagonal": "w pin k' l' law move ball sum",
    "locality_positive": "w pin k' sum",
    "locality_triple": "w pin k' l' law other move change ball",
    "locality_restrict": "sub localTest",
    "locality_transport": "w pin k' l' law other move change ball sum",
    "locality_restriction": "w",
    "locality_member": "s pin",
    "locality_select": "h",
    "locality_model": ""
}
GROUPS = list(REQUIRES)
USES = {
    "bi_col": "",
    "bi_sub": "",
    "bi_scale": "",
    "bi_add": "",
    "bi_axis": "am_null am_closed am_trans",
    "bi_diff": "am_unit am_null am_total bi_scale bi_add ad_right am_one_left am_zero_left",
    "bi_probe": "hs_form hs_total hs_row_cases hs_zero",
    "bi_unit": "bi_axis bi_probe packet_perp am_star_total hs_axis hs_div_total am_unit am_total bi_scale bi_col hs_first hs_swap hs_div_exact",
    "bi_remove": "hs_total hs_args hs_axis am_total hs_smul bi_diff bi_scale hs_minus_left hs_first am_one_right",
    "bi_separate": "hs_form bi_unit am_rev bi_sub bi_col bi_remove bi_axis hs_swap am_star_one bi_add bi_scale hs_first am_star_zero am_zero_right ad_axis hs_minus_left am_star_total hs_second hs_add_right",
    "bi_delete": "index_empty index_next",
    "bi_exists": "bi_delete bi_separate bi_col bi_sub",
    "bi_cases": "",
    "bi_unique": "bi_diff hs_form bi_cases hs_minus_left packet_perp bi_axis hs_row_cases am_refl",
    "bi_single": "bi_unique hs_unique hs_move",
    "bi_hermitian": "am_star_total hs_axis am_star_move am_refl bi_single hs_swap",
    "bi_relabel": "index_map am_refl",
    "bi_sum_scale": "ad_axis am_mul am_zero_right am_total bi_relabel am_congr am_refl",
    "bi_sum_add": "raq_medial bi_relabel",
    "bi_spike": "index_empty index_next index_map index_zero",
    "bi_expand": "index_map index_zero hs_first hs_swap am_star_one am_zero_left bi_spike am_one_left am_star_zero bi_sum_scale am_total ad_axis am_closed hs_axis am_move am_refl am_assoc bi_sum_add bi_unique hs_add hs_move ad_right bi_relabel",
    "bi_coordinates": "bi_expand index_map",
    "bi_evaluate": "am_mul hs_form hs_total hs_first am_zero_left hs_add am_move am_refl",
    "bi_pair_total": "hs_total bi_axis",
    "bi_axis_entry": "hs_axis",
    "bi_left": "bi_coordinates hs_form bi_evaluate bi_single index_product_total bi_axis_entry bi_pair_total hs_total bi_relabel hs_unique",
    "bi_right": "hs_total hs_args bi_left hs_form hs_swap index_product_adjoint bi_hermitian hs_adjoint index_product_total hs_axis bi_pair_total bi_relabel hs_unique",
    "bi_identity": "bi_left bi_right bi_cases hs_swap am_star_one am_unit hs_unique am_star_zero am_null",
    "bi_iff": "bi_exists packet_perp bi_axis am_one_live hs_unique",
    "bi_formula": "bi_coordinates index_map bi_pair_total bi_hermitian",
    "bi_products": "bi_left bi_right hs_swap am_star_one am_star_zero bi_cases am_trans hs_unique",
    "bi_laws": "bi_iff bi_hermitian bi_pair_total bi_single bi_formula hs_swap am_star_one am_star_zero bi_unique hs_move bi_products bi_identity",
    "bi_domain": "bi_laws bi_iff",
    "bi_faces": "bi_domain hs_anisotropic packet_nondegenerate",
    "bi_example": "hs_frame hs_basis_frame hs_form index_next index_empty am_unit am_null hs_swap am_star_zero packet_perp bi_laws hs_frame_zero bi_col",
    "bi_geometry": "bi_example bi_faces bi_domain",
    "bi_member": "au_criterion rax_solution_iff hs_member_rule bi_geometry",
    "bi_table": "normalize_criterion table_inputs bi_member",
    "bi_select": "table_select bi_member",
    "bi_model": "table_exists bi_select hs_member_read",
    "locality_zero": "weight_unsigned sixth_live",
    "locality_complement": "weight_tensor weight_flip",
    "locality_all": "locality_zero weight_tensor index_next index_empty",
    "locality_opposite": "sixth_pair sixth_cube whole_neg sixth_not_unit sixth_live weight_unsigned weight_value_unique weight_value_total weight_value_sum locality_zero weight_negate am_rev am_congr am_one_right am_refl",
    "locality_union": "locality_opposite am_one_live index_next index_empty",
    "locality_reverse": "ac_total repeat_mirror ac_compact am_star ac_star_product am_total am_star_axis am_star_rev am_star_congr am_refl",
    "locality_norm": "locality_reverse am_star_total ad_axis amplitude_unique ac_partner_unique",
    "locality_diagonal": "locality_norm chart_kernel_word index_map",
    "locality_positive": "packet_compact am_unit am_one_live packet_map hs_pair hs_cube hs_compact ad_axis cube_amplitude am_closed am_congr am_refl",
    "locality_triple": "chart_kernel_word",
    "locality_restrict": "",
    "locality_transport": "locality_diagonal locality_triple locality_positive chart_cross",
    "locality_restriction": "locality_restrict locality_complement locality_all locality_opposite locality_union",
    "locality_member": "au_criterion rax_solution_iff hs_member_rule bi_geometry locality_restriction locality_transport",
    "locality_select": "table_marked table_select locality_member",
    "locality_model": "table_exists locality_select hs_member_read"
}
MATCHES = {'locality_transport.match_1':['locality_transport']}
def inventory(ns,loc,old,earlier,rows,args,groups,generated):
    data={r[0]:r for r in rows}
    binders={a[0]:a for a in args}
    changed={n for n,(m,_,_) in loc.items() if m.split('/')[0] in LAYERS}
    wanted={ns+name for name in REQUIRES}
    require(changed==wanted|{ns+k for k in DEFS} and not changed & old.keys(),'module scope')
    helpers={ns+k for k in MATCHES}
    require(len(rows)==len(data) and data.keys()==old.keys()|changed|helpers,'missing or extra declaration')
    require(len(args)==len(binders) and binders.keys()==earlier.keys()|wanted,'wrong statements')
    for n,r in old.items():
        require(data[n]==r,'changed earlier declaration '+n)
    for n,a in earlier.items():
        require(binders[n]==a,'changed earlier argument '+n)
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
            key=n[len(ns):]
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
        todo=[ns+label]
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
        if label not in ('bi_model','locality_model'):
            require(not {'hs_direct_datum','hs_response_exists','shear_exists','Fld','table_exists'} & short,
                    'model dependence '+label)
        if label not in ('bi_member','bi_table','bi_select','bi_model',
                         'locality_member','locality_select','locality_model'):
            forbidden={'rax_solution','datum','hs_member','table_select','bi_member','bi_table'}
            require(not forbidden & short,'used solution during construction '+label+repr(forbidden & short))
        if label.startswith('bi_') and label not in ('bi_member','bi_table','bi_select','bi_model'):
            require(not any(v.startswith('locality_') for v in short),'stability assumed '+label)
        if label in ('bi_exists','bi_separate','bi_unit','bi_iff'):
            forbidden={'BiInverse','IndexProduct','BiLaws','BiGeometry','bi_left','bi_right','bi_example'}
            require(not forbidden & short,'inverse used to construct dual '+label+repr(forbidden & short))
        if label in ('bi_exists','bi_left','bi_right','bi_products','bi_formula','bi_expand'):
            require('DistinctAxis' not in short,'name separation used in '+label)
        if label in ('locality_all','locality_opposite','locality_union','locality_complement'):
            require(not {'BiLaws','bi_table','StabilityLocal','StabilityTransport'} & short,
                    'character proof used packet tests '+label)
    return data,binders,table(listing)


def criterion(ns,data,binders):
    """The exact same predicates on Q feed both extensions."""
    checks=[('bi_table','table_inputs'),('bi_select','table_select'),('locality_select','table_select')]
    report=[['theorem','supplier','direct_dependencies']]
    for name,ref in checks:
        def tests(n):
            return [(v,h,ds) for v,p,h,ds in binders[ns+n][1] if p]
        current=tests(name)
        require(current==tests(ref) and len(current)==1,'changed entry assumptions '+name)
        direct=set(current[0][2])
        require(not any(ns+k in direct for k in DEFS),'extension appears in input '+name)
        report.append([name,ref,c.show(sorted(direct))])
    for name,required in {
        'BiIndependent':{'PacketSpan'},
        'BiDual':{'PacketSpan','hs_form'},
        'BiInverse':{'BiDual','hs_form'},
        'BiLaws':{'BiDual','BiInverse','IndexProduct','am_star','am_mul','hs_form'},
        'BiGeometry':{'BiIndependent','BiLaws','IndexSum','PacketRadical'},
        'StabilityDiagonal':{'Amplitude','NormAt'},
        'StabilityTriple':{'Amplitude','SnocEdge'},
        'StabilityRestriction':{'IndexSum','WeightTrivial','MuSix','WeightValue','StabilityLocal'},
        'StabilityTransport':{'PacketPositive','StabilityLocal','StabilityDiagonal','hs_preserves'}
    }.items():
        deps=set(v.split('.')[-1] for v in data[ns+name][3])
        require(required<=deps,'changed formula '+name+repr(required-deps))
        report.append([name,'-',c.show(sorted(deps))])
    return table(report)


COMPARISONS={
    '200':('partial','locality_positive locality_diagonal locality_triple locality_transport locality_select',
           'On the selected affine charts normalized compact positivity, scalar residual diagonal, cyclic products and cross-ratio tests survive the two projective actions.',
           'No new representation comparison or global projective chart coverage. The two phase and cross-ratio predicates remain arbitrary.'),
    '220':('internal','bi_exists bi_unique bi_hermitian bi_formula bi_products bi_identity bi_laws bi_faces bi_example bi_table bi_select',
           'An independent finite packet in a span with zero radical has duals in the same span. Their Gram readings invert the original matrix on both sides and conjugate columns reconstruct each dual.',
           'The signed forms are internal. Nondegeneracy follows on the compact face and for spans containing a positive direction in the opposite sign convention. No identification with an external field.'),
    '298':('correction','locality_union locality_opposite locality_all locality_complement locality_restrict locality_select',
           'The product character can be trivial on two labels and nontrivial on both singletons. Descent on every finite subset is equivalent to labelwise descent. Triple and quadruple tests restrict.',
           'The obstruction concerns the product interpretation of the lock. No claim about realization of unrestricted weight assignments by external representations.')
}


def historical(ns,binders):
    source=list(csv.reader(io.StringIO((prior.OUT/'claims.tsv').read_text()),delimiter='\t'))
    rows=[source[0][:-2]+['frames']+source[0][-2:]]
    links=[['key','comparison','theorems','internal_result','boundary']]
    updates={}
    for row in source[1:]:
        key=row[0]
        status=row[-2]
        tag='-'
        if key in COMPARISONS:
            require(status=='unmapped' and row[2]=='assertion' and key not in updates,'prior scope '+key)
            tag,names,result,boundary=COMPARISONS[key]
            require(all(ns+n in binders and n in REQUIRES for n in names.split()),'missing supplier '+key)
            links.append([key,tag,','.join(names.split()),result,boundary])
            updates[key]=tag
            status='mapped'
        rows.append(row[:-2]+[tag,status,row[-1]])
    require(updates=={'200':'partial','220':'internal','298':'correction'},'scope statuses')
    prev=json.loads((prior.OUT/'totals.json').read_text())['scope']
    count=Counter(r[-2] for r in rows[1:] if r[2]=='assertion')
    require(count=={'mapped':prev['mapped']+3,'unmapped':prev['unmapped']-3},'scope delta')
    return table(rows),dict(count,named_assertions=prev['named_assertions'],new_items=updates,
                            definition_links=[]),table(links)


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='b8aaebdca848e5a1ecf81e1e84cf61770efdb7d242caa28251e58a4920adbd3e',
            'unexpected table checkpoint')
    before={n:item for n,item in locations.items() if item[0].split('/')[0] not in LAYERS}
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
    out['claims.tsv'],scope,out['comparisons.tsv']=historical(replay.NS,binders)
    sources=[ROOT/SOURCE[m]/(m+'.lean') for m in NEW]+[ROOT/'audit'/'PointSyntax.lean.inc',Path(__file__).resolve()]
    totals=dict(table_sha256=digest(stored),kernel_sha256=digest(raw),
        files={str(p.relative_to(ROOT)):digest(p.read_bytes()) for p in sources},
        modules=NEW,extra_definitions=len(DEFS),generated_match_helpers=len(MATCHES),extra_theorems=len(REQUIRES),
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
        require((OUT/name).read_bytes()==value,'stale frames '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed frames kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified dual frames and stability with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

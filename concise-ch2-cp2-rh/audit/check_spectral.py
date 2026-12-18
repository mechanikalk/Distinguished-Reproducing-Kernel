"""Audit finite Gram operators and both spectral bounds from the point equation."""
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
import check_table as table_stage
import check_frames as frames_stage
import check_transport as transport_stage
import check_recenter as recenter_stage
import check_unitrow as unitrow_stage
import check_germ as germ_stage
import check_contactlaw as contact_stage
import check_pointlaw as prior
from check_register import ROOT, SUPPLIER, verify, branches, require, digest, table, modules

OUT = ROOT/'verification'/'spectral'
LAYERS = {'spectral':['RHSpectral'+k for k in 'Entry Lift Rank Mixed Volume Signs Fourth Eigen Directions Index Count Multiplicity Chain Named Coordinates Bounds Closure'.split()]}
SOURCE = {m:d for d,ms in LAYERS.items() for m in ms}
NEW = list(SOURCE)


def local_sources(base,replay):
    loc,leaves=prior.local_sources(base,replay)
    for folder,mods in LAYERS.items():
        require(set(mods)=={p.stem for p in (ROOT/folder).glob('*.lean')},'module set '+folder)
    seen=set(modules()+anchor.NEW+row.NEW+packet.NEW+polar.NEW+gauge.NEW+recovery.NEW+incidence.NEW+inward.NEW+shared.NEW+basis.NEW+normalize.NEW+echo.NEW+diagonal.NEW+corner.NEW+silence.NEW+exact.NEW+probe.NEW+live.NEW+sample.NEW+report_stage.NEW+reach_stage.NEW+single_stage.NEW+pivot_stage.NEW+weave_stage.NEW+reread_stage.NEW+finish_stage.NEW+table_stage.NEW+frames_stage.NEW+transport_stage.NEW+recenter_stage.NEW+unitrow_stage.NEW+germ_stage.NEW+contact_stage.NEW+prior.NEW)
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
    return loc,leaves+['RHSpectralClosure']


def make_driver(base,leaves):
    return prior.make_driver(base,leaves).replace('"pointlaw-', '"spectral-')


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
        (base.BUILD/'spectral-roots').write_text('\n'.join(roots))
        (base.BUILD/'spectral-groups').write_text('\n'.join(
            label+' '+replay.NS+label for label in GROUPS))
        (base.BUILD/'SpectralCheck.lean').write_text(driver)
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
        for layer in (anchor,row,packet,polar,gauge,recovery,incidence,inward,shared,basis,normalize,echo,diagonal,corner,silence,exact,probe,live,sample,report_stage,reach_stage,single_stage,pivot_stage,weave_stage,reread_stage,finish_stage,table_stage):
            base.ROOT=layer.HERE
            base.CHAPTERS.extend(layer.NEW)
            for m in layer.NEW:
                base.build(m,cache,fd,False)
        for folder,ms in {**frames_stage.LAYERS,**transport_stage.LAYERS,**recenter_stage.LAYERS,**unitrow_stage.LAYERS,**germ_stage.LAYERS,**contact_stage.LAYERS,**prior.LAYERS}.items():
            base.ROOT=ROOT/folder
            base.CHAPTERS.extend(ms)
            for m in ms:
                base.build(m,cache,fd,False)
        base.CHAPTERS.extend(NEW)
        for m in NEW:
            base.ROOT=ROOT/SOURCE[m]
            base.build(m,cache,fd,False)
        cmd=base.guard.command(str(base.LEAN),[*base.FLAGS,'-R','.','SpectralCheck.lean'])
        require(base.guard.supervise(cmd,fd)==0,'inventory replay failed')
        return (base.BUILD/'spectral-audit.json').read_bytes()
    finally:
        os.close(fd)


DEFS = ["GramEntry","GramRead","GramEigen","GramMixed","GramBounds"]
GROUPS = ["spectral_entry","spectral_axis","spectral_unique","spectral_adjoint","spectral_zero","spectral_scale","spectral_add","spectral_read","spectral_lift","spectral_matrix","spectral_factor","spectral_rank","spectral_single","spectral_total","spectral_swap","spectral_mixed","spectral_selfadjoint","spectral_diagonal","spectral_volume","spectral_product","spectral_compact","spectral_strict","spectral_negative","spectral_even","spectral_positive","spectral_fourth","spectral_four","spectral_norm","spectral_eigen_scale","spectral_eigen","spectral_inner_swap","spectral_orthogonal","spectral_psd","spectral_nonnegative","spectral_opposed","spectral_vanish","spectral_miss","spectral_one","spectral_two","spectral_three","spectral_find","spectral_skip","spectral_cover_one","spectral_cover_two","spectral_cover_three","spectral_decide","spectral_count_one","spectral_count_two","spectral_count_three","spectral_chain","spectral_action","spectral_named","spectral_signed","spectral_faces","spectral_coordinates","spectral_bounds","spectral_closure","spectral_exists"]
MATCHES = {}
REQUIRES = {
    'spectral_entry':"w ra rb",
    'spectral_axis':"w a",
    'spectral_unique':"w x₁ x₂",
    'spectral_adjoint':"w ab ba",
    'spectral_zero':"w ab z",
    'spectral_scale':"w ab lm lb ly mx",
    'spectral_add':"w ab ac bc uv xy",
    'spectral_read':"w sum ry ru rb",
    'spectral_lift':"w sum ry ru",
    'spectral_matrix':"w sum entry",
    'spectral_factor':"w ra",
    'spectral_rank':"w sum ry a",
    'spectral_single':"w sum ry ru hi x₁ x₂",
    'spectral_total':"w sum ry ru rv",
    'spectral_swap':"w entry tz",
    'spectral_mixed':"w sum ry ra read rv other mix",
    'spectral_selfadjoint':"w sum ry ru rv uv vu",
    'spectral_diagonal':"w ri rj rk ij kt",
    'spectral_volume':"w aa bb cc ab ac bc ax by' cz vol zm ij kt",
    'spectral_product':"w aa bb cc ab ac bc ij kt",
    'spectral_compact':"w aa",
    'spectral_strict':"w pi pj ij",
    'spectral_negative':"w aa bb ip jq pp pq ab",
    'spectral_even':"w ip jq rj pp pq ij",
    'spectral_positive':"w aa bb cc pi pj pk ab ac bc",
    'spectral_fourth':"w aa bb cc ab ac bc ni nj nk au bu cu",
    'spectral_four':"w aa bb cc uu ni nj nk ab ac bc au bu cu",
    'spectral_norm':"w sum eig",
    'spectral_eigen_scale':"w sum eig pair cd",
    'spectral_eigen':"w sum ry eig",
    'spectral_inner_swap':"w sum uv vu",
    'spectral_orthogonal':"w sum ry eig other ne",
    'spectral_psd':"w sum ry ru p",
    'spectral_nonnegative':"w sum ry eig",
    'spectral_opposed':"w cp pp pd cd",
    'spectral_vanish':"w sum eig orth",
    'spectral_miss':"w sum ry ra read rv other miss",
    'spectral_one':"w sum ry ru orth val ha hb nab",
    'spectral_two':"w sum ry ru orth val ha hb hc nab nac nbc",
    'spectral_three':"w sum ry ru orth val ha hb hc hd nab nac nad nbc nbd ncd",
    'spectral_find':"enum test",
    'spectral_skip':"enum test ha a",
    'spectral_cover_one':"enum test exclude",
    'spectral_cover_two':"enum test exclude",
    'spectral_cover_three':"enum test exclude",
    'spectral_decide':"w real",
    'spectral_count_one':"w sum ry enum family orth",
    'spectral_count_two':"w sum ry enum family orth",
    'spectral_count_three':"w sum ry enum family orth",
    'spectral_chain':"w sum ry eig rv",
    'spectral_action':"w sum entry act pair",
    'spectral_named':"w sum ry entry act ru nz",
    'spectral_signed':"w",
    'spectral_faces':"w",
    'spectral_coordinates':"w a a a",
    'spectral_bounds':"w",
    'spectral_closure':"h",
    'spectral_exists':"",
}
USES = {
    'spectral_entry':"hs_total hs_sign_total",
    'spectral_axis':"hs_sign_axis hs_axis",
    'spectral_unique':"hs_sign_unique hs_unique",
    'spectral_adjoint':"hs_sign_star hs_adjoint",
    'spectral_zero':"hs_sign_zero hs_zero",
    'spectral_scale':"hs_second hs_sign_scale",
    'spectral_add':"hp_sign_sum hs_add_right",
    'spectral_read':"spectral_entry index_total",
    'spectral_lift':"spectral_add spectral_scale am_star_total",
    'spectral_matrix':"spectral_adjoint spectral_unique index_map",
    'spectral_factor':"hp_dot_scale hp_read_dot hs_sign_total sign_mul",
    'spectral_rank':"spectral_lift spectral_factor spectral_read hp_resolve",
    'spectral_single':"spectral_unique spectral_lift",
    'spectral_total':"spectral_lift spectral_read index_total",
    'spectral_swap':"hs_sign_star hs_swap",
    'spectral_mixed':"spectral_swap spectral_adjoint index_sum_star",
    'spectral_selfadjoint':"spectral_lift spectral_mixed spectral_adjoint",
    'spectral_diagonal':"hp_det am_zero_right",
    'spectral_volume':"spectral_diagonal hp_gram_det",
    'spectral_product':"spectral_volume rr_norm",
    'spectral_compact':"compact_square ro_transport",
    'spectral_strict':"ro_product am_zero",
    'spectral_negative':"packet_exclusion ball_lift_live",
    'spectral_even':"spectral_strict ag_distrib",
    'spectral_positive':"spectral_product spectral_even ro_quot",
    'spectral_fourth':"hs_frame_zero hs_first",
    'spectral_four':"spectral_fourth hs_sign_zero",
    'spectral_norm':"index_pair_total index_pair_diag index_live_label",
    'spectral_eigen_scale':"bi_sum_scale spectral_norm am_compose",
    'spectral_eigen':"spectral_selfadjoint spectral_eigen_scale am_cancel",
    'spectral_inner_swap':"index_sum_star ac_star_product",
    'spectral_orthogonal':"spectral_eigen spectral_inner_swap spectral_selfadjoint",
    'spectral_psd':"spectral_compact spectral_lift spectral_mixed",
    'spectral_nonnegative':"spectral_psd spectral_eigen ro_quot",
    'spectral_opposed':"spectral_strict ag_distrib",
    'spectral_vanish':"spectral_norm spectral_eigen_scale",
    'spectral_miss':"spectral_zero spectral_mixed",
    'spectral_one':"spectral_negative spectral_miss",
    'spectral_two':"spectral_positive spectral_miss",
    'spectral_three':"spectral_four spectral_miss",
    'spectral_find':"IndexSum",
    'spectral_skip':"bi_cases",
    'spectral_cover_one':"spectral_find bi_cases",
    'spectral_cover_two':"spectral_find spectral_skip",
    'spectral_cover_three':"spectral_find spectral_skip",
    'spectral_decide':"ro_trichotomy ro_proper",
    'spectral_count_one':"spectral_cover_one spectral_one spectral_opposed spectral_vanish",
    'spectral_count_two':"spectral_cover_two spectral_two spectral_strict spectral_vanish",
    'spectral_count_three':"spectral_cover_three spectral_three spectral_vanish",
    'spectral_chain':"spectral_selfadjoint bi_sum_add bi_sum_scale spectral_eigen_scale",
    'spectral_action':"spectral_matrix index_map",
    'spectral_named':"spectral_single spectral_matrix",
    'spectral_signed':"hs_reverse_sign hs_sign_unique",
    'spectral_faces':"spectral_signed incidence_compact incidence_partner hs_compact hs_partner",
    'spectral_coordinates':"hs_basis_solve hs_frame_compare hs_basis_frame",
    'spectral_bounds':"spectral_coordinates spectral_count_one spectral_count_two spectral_count_three spectral_nonnegative spectral_orthogonal spectral_chain spectral_rank spectral_matrix",
    'spectral_closure':"spectral_bounds pointlaw_closure spectral_faces hs_member_rule",
    'spectral_exists':"spectral_closure pointlaw_exists",
}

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
        if label!='spectral_exists':
            forbidden={'hs_direct_datum','hs_response_exists','shear_exists','Fld','table_exists',
                       'pointlaw_exists','DistinctAxis','datum','hs_exact_criterion','index_pair_first',
                       'index_orthogonal','index_real_eigen','index_pair_second','packet_features',
                       'packet_compact','Classical','propext','choice','sorryAx','sound'}
            require(not forbidden & short,'external or marked dependency '+label+' '+repr(forbidden & short))
        if label not in {'spectral_exists','spectral_closure'}:
            forbidden={'rax_solution','hs_member','pointlaw_closure','pointlaw_select','spectral_closure'}
            require(not forbidden & short,'circular dependency '+label+' '+repr(forbidden & short))
        if label in {'spectral_entry','spectral_lift','spectral_factor','spectral_rank',
                     'spectral_mixed','spectral_selfadjoint','spectral_one','spectral_two','spectral_three'}:
            require(not {'GramEigen','GramBounds','spectral_eigen'} & short,'eigenvalue assumption '+label)
    return data,binders,table(listing)


def criterion(ns,data,binders):
    """Follow proof-input dependencies through every mathematical definition."""
    core=['Contact.Row','Contact.A','Contact.Agree','Concise.NativeIncidencePlane.Origin',
          'JointProjection','ThreeProjections','SharedContact','ContactPath','PathReturn','ReturnMatch']
    goals=[(n,'h',core) for n in ('pointlaw_closure','spectral_closure')]
    upstream=binders[ns+'pointlaw_closure'][1]
    current=binders[ns+'spectral_closure'][1]
    require([b for b in upstream if b[1]]==[b for b in current if b[1]],'changed point equation inputs')
    out=[['theorem','hypothesis','definition','use','direct_definition_dependencies']]
    logic={'And','Or','Not','Iff','False','Exists'}
    for label,var,names in goals:
        key=ns+label
        refs=[ds for v,p,_,ds in binders[key][1] if p and v==var]
        require(len(refs)==1,'missing comparison hypothesis '+label)
        direct=set(refs[0])
        must={'Concise.NativeIncidencePlane.Origin','Contact.A',ns+'JointProjection',
              ns+'ThreeProjections',ns+'ContactPath',ns+'PathReturn',ns+'ReturnMatch'}
        require(must==direct-logic,'missing direct test '+label)
        stop=logic|{'Eq'}
        used=set()
        todo=list(direct)
        while todo:
            k=todo.pop()
            if k in stop or k in used:
                continue
            require(data[k][1]=='definition','nondefinition in input '+label+' '+k)
            used.add(k)
            todo.extend(data[k][3])
        expected={n if '.' in n else ns+n:n for n in names}
        require(used==expected.keys(),'changed comparison definitions '+label+' '+repr(used^expected.keys()))
        for k,n in expected.items():
            out.append([label,var,n,'direct' if k in direct else 'expanded',
                        c.show(sorted(expected[d] for d in data[k][3] if d in used))])
    return table(out)


COMPARISONS={
    '231':('Compact and noncompact spectral bounds','internal',
           'spectral_lift spectral_rank spectral_matrix spectral_psd spectral_action spectral_named spectral_eigen spectral_nonnegative spectral_orthogonal spectral_count_one spectral_count_two spectral_count_three spectral_chain spectral_bounds spectral_closure',
           'Every finite Gram action factors through three scalars. Compact eigenvalues are nonnegative. Positive and negative directions of the manuscript interior form have bounds two and one. Counts include orthogonal vectors at repeated eigenvalues.',
           'Over the recovered axis. Counts apply to any enumerated orthogonal eigenfamily. No assertion that a characteristic polynomial splits or that a complete eigenbasis has been constructed.'),
    '254':('Four-point compact packet','partial',
           'spectral_matrix spectral_rank spectral_psd spectral_action',
           'The necessary conditions on realized compact Gram matrices hold for arbitrary finite size, hence for four unit representatives.',
           'The converse Gram construction and the general four-column determinant equivalence remain open.'),
    '255':('Noncompact interior packet realization','partial',
           'spectral_matrix spectral_rank spectral_one spectral_two spectral_three spectral_action',
           'The necessary rank and inertia bounds hold on the full homogeneous carrier in the sign with a negative interior diagonal.',
           'No converse construction from the inertia of a given matrix.'),
    '256':('Compact-dual packet realization criterion','partial',
           'spectral_rank spectral_one spectral_two spectral_psd spectral_faces spectral_closure',
           'Both necessary Gram restrictions hold simultaneously on the two faces under their respective unit normalizations.',
           'Sufficiency, including the stated phase and cross-ratio conditions, remains open.')
}


def historical(ns,binders):
    rows=list(csv.reader(io.StringIO((prior.OUT/'claims.tsv').read_text()),delimiter='\t'))
    out=[rows[0][:-2]+['spectral']+rows[0][-2:]]
    links=[['key','comparison','theorems','internal_result','boundary']]
    updates={}
    for row in rows[1:]:
        key=row[0]
        status=row[-2]
        tag='-'
        if key in COMPARISONS:
            title,tag,names,result,boundary=COMPARISONS[key]
            require(row[2:4]==['assertion',title] and status=='unmapped' and key not in updates,
                    'unexpected claim '+key)
            require(all(ns+n in binders and n in REQUIRES for n in names.split()),'missing supplier '+key)
            links.append([key,tag,','.join(names.split()),result,boundary])
            updates[key]=tag
            status='mapped'
        out.append(row[:-2]+[tag,status,row[-1]])
    require(updates=={'231':'internal','254':'partial','255':'partial','256':'partial'},'changed claim scope')
    prev=json.loads((prior.OUT/'totals.json').read_text())['scope']
    count=Counter(r[-2] for r in out[1:] if r[2]=='assertion')
    require(count=={'mapped':prev['mapped']+4,'unmapped':prev['unmapped']-4},'unexpected totals')
    return table(out),dict(count,named_assertions=prev['named_assertions'],new_items=updates,
                           definition_links=[]),table(links)


def report(raw,locations,replay):
    stored=gzip.decompress((prior.OUT/'kernel.json.gz').read_bytes())
    require(digest(stored)=='6945318e1d6d849a7b7bc064581da7d687bddb1e0bc29626fc4d87317f37d066',
            'unexpected pointlaw checkpoint')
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
    totals=dict(pointlaw_sha256=digest(stored),kernel_sha256=digest(raw),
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
        require((OUT/name).read_bytes()==value,'stale spectral '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes())==raw,'changed spectral kernel ledger')
    totals=json.loads(outputs['totals.json'])
    print('Verified finite Gram spectra and rank with',totals['recorded_theorems'],'theorems,',totals['some_application'],
          'distinct theorems applied,',totals['supplied_propositions']+totals['additional_input_occurrences'],'automatically supplied proof arguments.')
    if args.inventory:
        print('Saved evidence checked. No Lean process started.')


if __name__=='__main__':
    main()

"""Offline consistency checks. Use replay.py or isolated.py for kernel checks."""
from replay import (ROOT, BASE, NS, INHERITED, checked_input, declarations, modules,
                    scopes, require, sha)
import argparse, gzip, json, subprocess, sys, re, collections

def read():
    d=json.load(gzip.open(ROOT/'audit.json.gz'))
    entries={r[0]:r for r in d['entries']}
    members=set(d['members'])
    local=declarations()
    own={n for n,(m,k) in local.items() if m not in INHERITED}
    prior=json.load(gzip.open(BASE/'audit.json.gz'))
    inherited=set(prior['members'])
    require(all(r==entries[r[0]] for r in prior['entries']),'Changed prior type, owner, kind or edges')
    require(sha(BASE/'ReturnSingleInput.lean')=='9998cc0f028955010bfe0eca93e887ce11e632dad8b19b391389babf66b932ec','Changed standalone input')
    require(checked_input()==(ROOT/'replay-input.txt').read_text(),'Changed replay program')
    log=(ROOT/'replay.log').read_text().splitlines()
    require(log==["'"+n+"' does not depend on any axioms" for n in local]+[
        'Corrupted proof rejected',
        'Verified '+str(len(members))+' arbitrary recording chains under rf_solution',
        'Verified '+str(len(members))+' paired memberships under rf_solution for all n and m'],
        'Axiom, negative control or recording evidence incomplete')
    require(d['trust']==0 and len(entries)==len(d['entries'])==12695,'Replay scope')
    require(len(set(d['generated']))==len(d['generated'])==106 and
            set(d['generated']).isdisjoint(entries),'Unexpected additional recursors')
    require(members=={n for n,r in entries.items() if r[2]=='theorem'} and
            len(d['members'])==len(members)==9895,'Proof coverage')
    require(len(prior['entries'])==12596 and len(inherited)==9829 and inherited<=members,'Prior names missing')
    require(len(own)==84 and len(members&own)==65,'Extension coverage')
    require(len(modules())==17 and len(local)==84,'Module inventory')
    additional=members-inherited-own
    require(len(additional)==1,'Unexpected additional theorem count')
    require(sha(ROOT/'extra.tsv')=='b487a981ff468f876c955e6ea0fbf422e707f611c8129af4217f66c8234da54a','Changed extra names')
    require((ROOT/'extra.tsv').read_text()=='name\tmodule\n'+''.join(
            n+'\t'+entries[n][1]+'\n' for n in sorted(additional)),'Additional theorem inventory')
    blocked=set((ROOT/'forbidden.txt').read_text().splitlines())
    for n,(key,m,k,t,edges) in entries.items():
        require(k in {'definition','theorem','constructor','inductive','recursor','opaque'} and
            not n.startswith(('Mathlib','Drk','sorryAx')) and m not in blocked and
            not m.startswith(('Mathlib','Drk','Energy')) and n not in
            {'Classical.choice','Quot.sound','propext'} and set(edges)<=entries.keys(), n)
    for n,(m,k) in local.items():
        require(entries[n][1]==m and (k=='theorem')==(n in members),'Wrong owner or kind '+n)
    sets={k:set(d[k]) for k in [*scopes(),'direct']}
    for k,names in sets.items():
        require(len(names)==len(d[k]) and names<=entries.keys() and
                all(set(entries[n][4])<=names for n in names),'Broken graph '+k)
    for k,roots in scopes().items():
        seen=set()
        work=list(roots)
        while work:
            n=work.pop()
            if n not in seen:
                seen.add(n)
                work.extend(entries[n][4])
        require(seen==sets[k],'Not the dependency closure of '+k)
    elementary=['literal','basis','motion','metric','radial','turn','frame','equivalence',
                'central','cell','arithmetic','geometry']
    for k in elementary+['solution','recording','recovery','geometrynew','readscale','sides',
                         'repeat','pattern','localtest','cut','minimal','actual']:
        require(d[k]==prior[k] and sets[k]<=sets['direct'],'Changed abstract scope '+k)
        require(not any(n.startswith(('Concise.FieldModel.', 'Concise.ClaudeModel.',
                         'Concise.Hamilton.', 'Concise.ThirdLab.', 'Concise.ThreeField.'))
                        for n in sets[k]),'Model used by '+k)
    require(not any('Concise.'+p in n for n in sets['direct'] for p in
            ['FieldModel.','ClaudeModel.','Hamilton.','ThirdLab.','ThreeField.']),'Model used by abstract proof')
    require(sets['newproofs']<=sets['direct'],'Local proof outside direct slice')
    require(len(sets['first'])==1833 and len(sets['first']&members)==1460 and
            len(sets['direct'])==9353 and len(sets['direct']&members)==7348,'Slice count')
    require(sets['newproofs']<=sets['pure']<=sets['direct'] and sets['first']<=sets['pure'],
            'Incomplete reduced replay')
    require(len(sets['pure'])==3107 and len(sets['pure']&members)==2498,'Reduced size')
    for k in ('axisfree','signed','names','closure','pair','both','chains','reverse','strength'):
        require(sets[k]<=sets['pure'],'Outside reduced layer '+k)
    for k in ('names','closure','both','chains','reverse','strength'):
        require('Concise.ContactInput.datum' in sets[k],'Missing input in '+k)
    for k,roots in {'both':['pure_marked','pure_names','pure_pair','pure_carry','pure_act_agrees'],
                    'closure':['pure_again','pure_core_roots','pure_law','pure_core_datum'],
                    'reverse':['pure_solution','pure_back','pure_back_flip','pure_pointed_iff'],
                    'strength':['pure_chain_iff','pure_solution','pure_back','pure_read_both']}.items():
        require(all(NS+n in sets[k] for n in roots),'Missing proof path '+k)
    require(set(prior['pure'])<=sets['pure'] and set(prior['direct'])<=sets['direct'] and
            sets['priorsquares']==set(prior['newproofs']),'Missing prior subgraph')
    for k in ('neutral','scalarunit','operators','centerlaw','opposite','twotables','normalized',
              'shell','lines','intrinsic'):
        require(sets[k]<=sets['pure'],'Outside reduced layer '+k)
    for k in ('opposite','twotables','lines','intrinsic'):
        require('Concise.ContactInput.datum' in sets[k],'Wrong input for '+k)
    for k,roots in {'centerlaw':['mg_central_unit','mg_mirror','mg_center_root','mg_central_sign_action'],
                    'opposite':['mg_center_classify','mg_center_across','mg_center_flip','mg_opposite'],
                    'twotables':['mg_dual','mg_center_root','mg_links','mg_other','mg_exact','mg_distinct'],
                    'lines':['UnitExterior.pole','UnitExterior.polar','mg_metric','mg_sides'],
                    'intrinsic':['mg_center_root','mg_selected','mg_response_scalar','mg_dual',
                                 'mg_first','mg_second','mg_ball','mg_sphere','mg_recover',
                                 'mg_separate','mg_cone_domain','mg_metric']}.items():
        require(all(NS+n in sets[k] for n in roots),'Incomplete dependency path '+k)
    require(not sets['neutral']&members,'Primitive transformation depends on proofs')
    require(not any(n.split('.')[-1] in ('Plus','Times','Radial','IntrinsicSum','ProjectiveScale',
             'sgl_frame','Start','rf_solution','mg_side','mg_affine','Adjoint','pairing','datum')
             for n in sets['neutral']),'Extra structure used in unmarked operation')
    require(not any(n.startswith(('Nat.','Bool.')) for n in sets['pure']),'Core arithmetic in reduced replay')
    for k in ('pure','marks','extension','scalar','first','coordinates'):
        require(not {'Nat','Bool'} & sets[k], 'Numeric or Boolean primitive in '+k)
    for k in ('axes','intersection','exterior'):
        require('Nat' not in sets[k], 'Numeric primitive in '+k)
    for k in ('first','exterior','induced','common'):
        require('Concise.ContactInput.datum' in sets[k], 'Missing original statement in '+k)
    require(not {NS+n for n in ('rf_law','rf_solution','Dual','fold_record')} & sets['first'],
            'Later layer used in direct scalar comparison')
    require(all(NS+n in sets['first'] for n in ('cor_seed','uc_roots','cor_adjoin','cor_invert',
            'cor_match','cor_unique','cor_present')), 'Incomplete comparison')
    require(all(NS+n in sets['common'] for n in ('ix_return','cor_match','cor_exact','ix_law')),
            'Incomplete original-label proof')
    require(not ({NS+n for n in ('ge_pair','ge_pair_match','gp_exists','ge_first','idc_chart',
            'idc_unique','idc_actual','idc_cover','gp_coverage')} & sets['newproofs']),
            'Old comparison supplier still used')
    for k in ['geometrynew','readscale']:
        require('Nat' not in sets[k] and 'Concise.ContactInput.datum' in sets[k],k)
    for k in ['frame','cell','arithmetic','solution','recovery','geometrynew','readscale']:
        require(not any('TransverseLab' in n for n in sets[k]),'Skew interface used by recovery')
    require(NS+'sgl_datum' in sets['recovery'] and NS+'ent_inhabited' not in sets['recovery'] and
            'Concise.ContactInput.datum' in sets['recovery'],'Recovery input')
    for k in elementary:
        require(not {'Nat','Bool'}&sets[k],k)
        require(not {'rf_solution','fold_record','Dual'} & {n.split('.')[-1] for n in sets[k]},k)
    for k in ['motion','metric','radial','turn','frame']:
        require(not {'ent_datum','sgl_datum','pmx_datum','cpx_datum','rs_test','uc_process','gr_return','ex_joint'} &
            {n.split('.')[-1] for n in sets[k]},'Cyclic dependency '+k)
    for k in ['inhabited','dimension','independence','universal','strict','folded','gap','comparison']:
        require(any('Concise.FieldModel.' in n for n in sets[k]),'Missing concrete witness')
    for name in ['geometrynew','readscale','universal','strict','folded']:
        require('Concise.ContactInput.datum' in sets[name],'Missing datum in '+name)
    pattern={n for n in sets['pattern'] if n.startswith('Concise.')}
    require(pattern=={'Concise.FiniteGrid.test','Concise.FiniteGrid.parallel'} and
            not sets['pattern'] & {'Nat','Bool','Eq'} and
            sets['pattern'].isdisjoint(members),'Diagram is not purely relational')
    require(all(sets[k]==set(prior[k]) for k in set(prior)&set(scopes())-{'newproofs','alllocal','pure'}),
            'Changed original inputs or recovery scope')
    basis=sets['basis']
    definitions={n for n in basis if n.startswith('Concise.')}
    require(len(definitions)==18 and len(basis)==31 and basis.isdisjoint(members) and
            collections.Counter(entries[n][2] for n in definitions)==
            {'definition':16,'inductive':1,'constructor':1},'Unexpected modular datum')
    require(sets['literal']==(basis-definitions)|{'Concise.ContactInput.datum'} and
            all(entries[n][1] in {'Init.Prelude','Init.Core'} for n in basis-definitions),
            'Independent statement has extra dependencies')
    require(sets['squares']==(basis-definitions)|{'Concise.ContactInput.squares'},
            'Changed local input vocabulary')
    require(entries['Ne'][1:3]==['Init.Core','definition'] and set(entries['Ne'][4])=={'Not','Eq'},'Definition of inequality')
    require(sets['phase']==(basis-definitions)|{'Concise.ContactInput.phase','Ne'},'Extra condition vocabulary')
    require(sha(BASE/'ReturnBareInput.lean')=='11d427f899a8f15b942eb49dcca140d24d2c028cc6eceff6ab59b081859b9c08','Changed square input')
    require(sha(ROOT/'history/type-audit.tsv')=='ab10b97f2893d56c8bcd2d9f0c203bf071ab6b2a9d3df1e3686750758f6a0c62','Changed type audit')
    require(not {'Concise.ContactInput.phase',NS+'rf_solution',NS+'op_cycle'}&sets['path'],'Path uses later structure')
    require(not sets['onephase'] & {NS+'op_exists',NS+'ls_exists',NS+'op_failure',NS+'op_historical'},'Used examples for recovery')
    require(sets['operations'].isdisjoint(members) and
            not any(n.split('.')[-1] in ('datum','squares','ent_kernel','ent_same','ent_mul',
                'ent_add','IntrinsicSum','Times','Plus','ProjectiveScale','Adjoint',
                'rf_solution','sgl_frame','Start','ls_marked') for n in sets['operations']),
            'Primitive operation depends on later structure')
    require(sets['alllocal']==sets['newproofs'] | sets['phaseexists'] | sets['phasefails'] | sets['globalrecord'],
            'Missing concrete theorem paths')
    concrete={n for n,(m,_) in local.items() if m=='ReturnOneModels'}
    require(own-sets['pure']==concrete=={NS+n for n in ('op_exists','op_failure','op_recorded','op_historical')},'Local coverage')
    for k in ('squares','operations','relay','partial','partialtest','calibrate','repeatrow','propagate',
              'oldnew','rawops','quarter','returnnew','synthesis','priorforms'):
        require(sets[k]<=sets['pure'],'Missing reduced scope '+k)
    for k in ('calibrate','partialtest','repeatrow','propagate'):
        require(not {NS+n for n in ('ent_datum','sgl_datum','sgl_iff','ls_equivalent','rf_solution',
                'uc_process','pure_solution','ls_recovery','ls_solution')} & sets[k] and
                not {'Concise.ContactInput.datum','Concise.ContactInput.squares'} & sets[k],
                'Unexpected return dependency in '+k)
    for k,seq in {
        'phasetest':['op_replace','op_mate','op_prepare','phl_marked','phl_iff','op_link'],
        'onephase':['op_solution','op_recovery','op_fold','op_fixed','op_observe','op_axis','op_partial',
                    'op_project','op_independent','op_build','ls_universal','ls_quarter','ls_difference',
                    'ls_reversals','ls_product','pt_incoming','pt_table_map','pt_column_iff','mg_exact'],
        'aliases':['pt_tests','pt_no_squares','pt_no_solution'],
        'phaseexists':['op_register','ls_exists'],
        'phasefails':['ls_failure','op_prepare','op_exact'],
        'globalrecord':['op_recorded','op_exists','op_strength','op_historical'],
        'squaresexists':['sgl_exists','ls_equivalent','ls_register'],
        'squaresfails':['sgl_failure','ls_partial_of','ls_cycle_iff'],
        'repeatrow':['ls_orders','ls_promote','ls_commute','ls_faithful','ls_twice'],
        'propagate':['ls_every','wa_stage','wt_restore'],
        'oldnew':['ls_fixed','ls_period_iff','ls_step','ls_grid_of','ls_universal','pure_pointed_iff'],
        'synthesis':['ls_quarter','ls_half_turn','ls_pointed','ls_sum',
                     'ls_difference','ls_reversals','ls_increment_normal','ls_product','ls_skew','mg_exact'],
        'returnnew':['ls_equivalent','pure_strength','mg_dual_return']
    }.items():
        require(all(NS+n in sets[k] for n in seq),'Incomplete proof path '+k)
    require(all({'Concise.ContactInput.datum','Concise.ContactInput.squares'}<=sets[k] for k in
      ('oldnew','synthesis','returnnew','squaresexists','squaresfails')),'Missing statements')
    require(sha(BASE/'coherence-history.json')=='433f8caf16841e4ed6e759955a36368d878804f4468d339916f25e7510abdcf3',
            'Changed historical ledger')
    from layers import program
    import zipfile
    for key,numrec in [('pure',29),('direct',83)]:
        selected=[[n,k,deps] for n,m,k,typ,deps in d['entries'] if n in sets[key]]
        require((ROOT/(key+'-kernel.txt')).read_text()==program(key,selected),
                'Changed subset replay '+key)
        require((ROOT/(key+'-kernel.log')).read_text().splitlines()==[
            "'Concise.ContactInput.datum' does not depend on any axioms",
            "'Concise.ContactInput.squares' does not depend on any axioms",
            "'Concise.ContactInput.phase' does not depend on any axioms",
            'Corrupted proof rejected',
            f'Verified {len(sets[key]&members)} arbitrary recording chains under rf_solution',
            f'Replayed {len(selected)} declarations, {len(sets[key]&members)} theorems, {numrec} additional recursors at trust level zero'],
            'Subset control evidence '+key)
        if key=='pure':
            with zipfile.ZipFile(ROOT/'Phase.zip') as archive:
                require(archive.testzip() is None,'Small archive')
                import hashlib
                for line in archive.read('SHA256SUMS').decode().splitlines():
                    digest,path=line.split('  ',1)
                    require(hashlib.sha256(archive.read(path)).hexdigest()==digest,path)
                for src,dst in [('Phase.md','README.md'),('pure-kernel.txt','Check.lean'),
                                ('pure-kernel.log','expected.log'),('squares_runner.txt','run.py'),
                                ('prior/ReturnSingleInput.lean','source/ReturnSingleInput.lean'),
                                ('prior/ReturnBareInput.lean','source/ReturnBareInput.lean'),
                                ('compiler.txt','compiler.txt')]:
                    require(archive.read(dst)==(ROOT/src).read_bytes(),dst)
                require(json.loads(gzip.decompress(archive.read('edges.json.gz')))==selected,'Small graph')
                terminals=set(scopes()['pure'])
                require(archive.read('statements.txt').decode()==''.join(n+'\n'+t+'\n\n'
                    for n,m,k,t,e in d['entries'] if n in terminals),'Terminal theorems')
                for n,(m,k) in local.items():
                    if n in sets[key]:
                        require(archive.read('source/'+m+'.lean')==modules()[m].read_bytes(),m)
    import recovery
    recovery.offline()
    from rows import rows_program
    partial=[[n,k,deps] for n,m,k,t,deps in d['entries'] if n in sets['repeatrow']]
    require((ROOT/'row-kernel.txt').read_text()==rows_program(partial),'Propagation replay')
    require((ROOT/'row-kernel.log').read_text().splitlines()==[
        'Corrupted proof rejected',
        'Replayed 379 declarations, 263 theorems, 4 additional recursors at trust level zero'],
        'Propagation evidence')
    require((ROOT/'mutation.log').read_text().splitlines()==['Well-typed standalone input',
        'Well-typed mutation','Stored proof data rejected after deleting the period clause from the comparison statement.'],
        'Input mutation evidence')
    require(len(sets['repeatrow'])==379 and len(sets['repeatrow']&members)==263 and
            {n.split('.')[-1] for n in sets['repeatrow']}.isdisjoint(
                {'Plus','Times','IntrinsicSum','ProjectiveScale','sgl_frame','ls_marked','rg_recur'}),
            'Unexpected prerequisites in the row proof')
    with zipfile.ZipFile(ROOT/'Rows.zip') as archive:
        require(archive.testzip() is None,'Propagation archive')
        for line in archive.read('SHA256SUMS').decode().splitlines():
            digest,path=line.split('  ',1)
            require(hashlib.sha256(archive.read(path)).hexdigest()==digest,path)
        for src,dst in [('Rows.md','README.md'),('row-kernel.txt','Check.lean'),
                        ('row-kernel.log','expected.log'),('compiler.txt','compiler.txt'),
                        ('prior/ReturnBareOrder.lean','source/ReturnBareOrder.lean'),
                        ('prior/ReturnBareCycle.lean','source/ReturnBareCycle.lean')]:
            require(archive.read(dst)==(ROOT/src).read_bytes(),dst)
        require(json.loads(gzip.decompress(archive.read('edges.json.gz')))==partial,'Row graph')
    print('Checked',len(entries),'submitted declarations +',len(d['generated']),'recursors,',
          len(members),'theorems including',len(inherited),'prior proofs')
    return entries,members,sets,local,own

def documents(e,members,sets,local,own):
    labels={
        "literal": "Standalone input",
        "basis": "Modular input",
        "motion": "Elimination of stationary geometry",
        "metric": "Metric calibration and derived asymmetry",
        "radial": "One positive contact and radial restoration",
        "turn": "Transverse rotation and individual contacts",
        "frame": "Equivalent frame at fixed marks",
        "equivalence": "Equivalence of the standalone statements",
        "central": "Pair actions and a distinguished cell",
        "cell": "One common positive probe for each pair of motions",
        "arithmetic": "Arithmetic from the standalone input",
        "solution": "Selection of both tables at the marked point",
        "recovery": "Full recovery and paired recording",
        "recording": "Meaning of membership",
        "inhabited": "Unconditional existence",
        "geometry": "Three coordinates over commutative skew scalars",
        "dimension": "Constructed three-coordinate example and growth",
        "independence": "Growing quaternion example",
        "pattern": "Finite incidence test",
        "sides": "Transport between the two faces and obstruction to maps",
        "fieldtest": "Pattern and doubled unit in complexified plane models",
        "repeat": "Three successive moves in any frame",
        "gap": "Unmarked relations and the three-move separation",
        "geometrynew": "Projection and measurements on homogeneous triples from the datum",
        "readscale": "Nonzero rescaling and adjoint invariance from the datum",
        "localtest": "Visibility on an induced finite stage of the history",
        "cut": "Transfer to the actual subset",
        "minimal": "Intrinsic image, iteration and measurements along a given axis correspondence",
        "actual": "Original-label restriction along a given axis correspondence",
        "universal": "Existence of the common induced solution",
        "strict": "Explicit proper induced solution and finite distinction",
        "folded": "Recording across the two levels",
        "comparison": "Earlier comparison using a generated reference plane",
        "marks": "Shared marks and signed differences",
        "extension": "Extension by an inverse or nonnegative root",
        "scalar": "Unique arithmetic comparison of generated fixed axes",
        "first": "Unique comparison from the literal datum",
        "coordinates": "Generated coordinates in one plane",
        "axes": "Two arithmetic comparisons given a fixed-line match",
        "orientations": "The two orientations including both signed tables",
        "intersection": "Arithmetic and idempotence on the generated restriction",
        "induced": "Restriction of one literal input to its original labels",
        "common": "Direct comparison on original labels from any two inputs",
        "exterior": "Signed exterior pairing and polar-line spread",
        "axisfree": "Frame and return law on a source",
        "signed": "The exact action and its two readings",
        "names": "A solution on the original names",
        "closure": "The generated chart repeats the input",
        "pair": "Two orientations on the generated part",
        "both": "Both readings on the names of two inputs",
        "chains": "Arbitrary sequences of recordings",
        "reverse": "Equivalence at the same marked unit",
        "strength": "Logical strength of a recording",
        "inheritedpure": "Earlier closure package",
        "neutral": "Unmarked operation on binary incidence",
        "scalarunit": "Roots of the recovered unit",
        "operators": "Central contacts, isometry counterexample and conjugation",
        "centerlaw": "Classifying maps that commute with all self-bridges",
        "opposite": "Second polarity, involution and common symmetries",
        "twotables": "Exactly two relations for fixed solution tables",
        "normalized": "Homogeneous forms and projection readings",
        "shell": "Positive domain, boundary and exterior",
        "lines": "Signed pole, exterior pairing and polar-line spread",
        "intrinsic": "Central actions, same original tables and measurement domains",
        "priorforms": "Prior polarity and measurement package",
        "squares": "Previous local squares statement",
        "operations": "Motion definitions for scalar operations",
        "relay": "Forward tests on the transverse motions",
        "partialtest": "Frame after deleting radial repetition",
        "partial": "Separating and combining the local conditions",
        "calibrate": "Calibration by four applications of one motion",
        "repeatrow": "From local repetitions to all paired readings",
        "propagate": "Global return under the given turn and all pairs",
        "oldnew": "Equivalence at fixed marks and fixed motions",
        "rawops": "Arithmetic and its interpretation on a chart",
        "quarter": "Skew rotation on the original names",
        "returnnew": "Both polarities, solutions and recording",
        "synthesis": "Local input through simultaneous arithmetic and symmetry",
        "squaresexists": "Concrete existence and recording of the local input",
        "squaresfails": "Growing model without the last repetition test",
        "priorsquares": "Earlier local tests and scalar reconstruction",
        "phase": "New one-phase statement",
        "path": "Transport of the reversed partner and paths",
        "phasetest": "Distinguishing motion and single-target criterion",
        "columns": "Separation by a common column or unique evaluation",
        "aliases": "Counterexample with duplicate names",
        "incoming": "Characterization of the incoming point by one contact",
        "observed": "Recovery from observed destination contacts",
        "gridfixed": "Fixed markers and the single comparison per target",
        "phaseequiv": "Equivalence with previous inputs and solutions",
        "onephase": "Arithmetic, symmetry and recording under the new input",
        "phaseexists": "Concrete existence and registration",
        "phasefails": "Growth and failure for every distinguishing motion",
        "globalrecord": "Logical strength when the entire solution can vary",
        "newproofs": "80 local declarations outside the concrete examples",
        "alllocal": "All 84 local declarations",
        "pure": "Reduced replay without Nat, Bool or field models",
        "direct": "Field-model-free part checked separately"
    }
    scope=['# What each proof uses','',
        'Each row counts a transitive dependency closure. The rows overlap. A check mark means the indicated declaration occurs somewhere in the closure. The full names and edges are stored in [the graph](audit.json.gz).','',
        '| Scope | Declarations | Theorem proofs | Nat | Bool | Field model code |',
        '|---|---:|---:|:---:|:---:|:---:|']
    for k,label in labels.items():
        group=sets[k]
        flags=['✓' if i else '–' for i in ['Nat' in group,'Bool' in group,
           any('Concise.FieldModel.' in n or 'Concise.ClaudeModel.' in n for n in group)]]
        scope.append(f'| {label} | {len(group):,} | {len(group&members):,} | '+ ' | '.join(flags)+' |')
    scope+=[f'| Combined replay | {len(e):,} | {len(members):,} | ✓ | ✓ | ✓ |','',
      'The reduced replay includes the previous reduced data and all local results except the four in ReturnOneModels. All four are checked in the cumulative replay. Earlier proofs retain natural numbers and Boolean signs in the larger selections. The field column records dependencies on the abstract or constructed field examples. The four separately extracted proof graphs omit these examples. The [five selected results](recovery-roots.tsv) are also counted separately.','',
      '## What enters the datum','',
      'The earlier two standalone conditions each use one definition plus the same 13 core declarations. The new one also uses Ne, the core definition of inequality. The earlier modular presentation uses 16 definitions and the Bridge structure with its constructor. The table lists the project constants in the type and body of sgl_datum, including their transitive dependencies. The last column lists the project names used directly.','',
      '| Declaration | Module | Direct project dependencies |','|---|---|---|']
    project={n for n in sets['basis'] if n.startswith('Concise.')}
    for n in sorted(project):
        mod=e[n][1]
        name='Bridge.mk' if n.endswith('.Bridge.mk') else n.split('.')[-1]
        deps=', '.join(sorted(x.split('.')[-1] for x in set(e[n][4])&project)) or '–'
        scope.append(f'| {name} | {mod} | {deps} |')
    scope+=['','The remaining 13 names are '+', '.join(sorted(sets['basis']-project))+'.','',
        'The exact proof type of every new theorem, including every hypothesis, is in the [inventory](inventory.md).']
    short=lambda s:s.replace(NS,'').replace('Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.','State.')
    def role(n):
        return ', '.join(labels[k] for k,g in sets.items() if k not in ('newproofs','alllocal','pure','direct') and n in g) or 'Supporting result'
    inventory=['# Local declarations','',
        'The 65 named theorems and 19 definitions and abbreviations in the new modules are listed here. The [additional names](extra.tsv) list earlier proofs newly needed by the graph. Namespaces are shortened for display. The [complete graph](audit.json.gz) retains the original types and edges, including all predecessors and generated helpers.','']
    for mod in sorted(set(modules())-INHERITED):
        inventory+=['## '+mod,'']
        path=modules()[mod]
        lines=path.read_text().splitlines()
        for n,(m,k) in local.items():
            if m!=mod: continue
            name=n.split('.')[-1]
            line=next(i+1 for i,s in enumerate(lines) if re.match('^'+k+' '+name+r'\b',s))
            inventory+=[f'### [{name}]({mod}.lean#L{line})','',k.capitalize()+' · '+role(n),'',
                chr(96)*3+'lean',short(e[n][3]),chr(96)*3,'']
    ordered=[k for k in labels if k not in ('literal','basis','newproofs')]
    body=['theorem\tmodule\t'+'\t'.join(ordered)+'\tpaired_recording\tstatement_json']
    for name in sorted(members):
        body.append('\t'.join([name,e[name][1]]+[str(int(name in sets[k])) for k in ordered]+
                  ['1',json.dumps(e[name][3],ensure_ascii=False)]))
    scope+=['','The [proof index](proof-index.tsv) gives the full printed theorem types and scope membership. A 1 means the proof occurs in that dependency closure. A 0 says nothing about whether the theorem can be derived by another proof.']
    return {'proof-index.tsv':'\n'.join(body)+'\n','scopes.md':'\n'.join(scope)+'\n','inventory.md':'\n'.join(inventory)+'\n'}

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--save',action='store_true')
    args=ap.parse_args()
    for f,data in documents(*read()).items():
        if args.save:
            (ROOT/f).write_text(data)
        else:
            require((ROOT/f).read_text()==data,'Report changed '+f)
    subprocess.run([sys.executable,'-B','ledger.py'],cwd=ROOT,check=True)
    subprocess.run([sys.executable,'-B',str(ROOT/'history/inspect_types.py')],cwd=ROOT,check=True)
    subprocess.run([sys.executable,'-B',str(ROOT/'history/axioms.py')],cwd=ROOT,check=True)
    if not args.save:
        for line in (ROOT/'SHA256SUMS').read_text().splitlines():
            checksum,path=line.split('  ',1)
            require(sha(ROOT/path)==checksum,'File changed '+path)
    print('Verified saved evidence and historical comparison')

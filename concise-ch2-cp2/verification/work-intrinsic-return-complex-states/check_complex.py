"""Offline audit and optional packaging. A new kernel check is replay_complex.py."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
import zipfile
import textwrap
import tempfile
from replay_complex import ROOT, PREV, DIGEST, NS, MODULES, MODEL_ROOTS, sha, assemble, require

FILES = ([m+'.lean' for m in MODULES] +
    'ReturnSigned.zip README.md replay_complex.py check_complex.py lean.sh lean_path.txt forbidden.txt '
    'complex-input.txt complex-replay.log complex-audit.json complex-inventory.md complex-inputs.md complex-premises.md complex-history.json'.split())

def history(a):
    with zipfile.ZipFile(ROOT/'ReturnSigned.zip') as z:
        prev=json.loads(z.read(PREV+'signed-history.json'))
    groups=prev['classes']
    counts=Counter(groups.values())
    require(len(groups)==7343 and counts==Counter(primary=4269,energy=36,legacy=320,
        replaced=35,helper_replaced=112,type_repaired=33,open_repaired=9,trace_recovered=18,accept_recovered=21,open_types=2271,arith_recovered=63,quotient_recovered=1,open_filtered=153,open_search=2),
        'historical partition')
    require({n for n,k in groups.items() if k.startswith('open_') or k.endswith('replaced')}.isdisjoint(
        n for n,m,k,t in a['entries']), 'historical axiom-dependent proof')
    return json.dumps(dict(archive=DIGEST,counts=counts,classes=groups),sort_keys=True,indent=1)+'\n'

def short(text):
    stripped = re.sub(r'Concise\.NativeIncidence(?:Plane|Diagram)\.(?:[a-zA-Z0-9_]+\.)*([a-zA-Z0-9_]+)', r'\1', text)

    return textwrap.fill(' '.join(stripped.split()), width=98, subsequent_indent='  ',
        break_long_words=False,break_on_hyphens=False)

def inventory(a):
    out = ['# New statements and definitions', '',
        'The statements use the local notation of the source modules. The links give the source lines. '
        'Every entry has an empty axiom list. The full dependency signatures, including imported '
        'declarations, are in [complex-audit.json](complex-audit.json).', '']
    for m in MODULES:
        lines=(ROOT/(m+'.lean')).read_text().splitlines()
        out += ['## '+m,'']
        rows={r['name'].removeprefix(NS):r for r in a['rows'] if r['module']==m}
        for i,line in enumerate(lines,1):
            if not line.startswith(('theorem ', 'def ')):
                continue
            ident=line.split()[1]
            row=rows[ident]
            declaration='\n'.join(lines[i-1:]).split('\n\n',1)[0]
            signature=declaration
            if row['kind']=='theorem':
                # Exclude the proof, including inline term proofs. Keep the let
                # bindings which belong to the statement.
                end=re.search(r'(?m)^(?!.*\blet\s)[^\n]*?( :=)(?:\s|$)', declaration)
                require(end is not None, 'unparsed proof of '+ident)
                signature=declaration[:end.start(1)]
            out+=['### ['+ident+']('+m+'.lean#L'+str(i)+')', '', row['kind'].capitalize(),
                '', '```lean', signature, '```','']
    return '\n'.join(out)

def basis(a, entries):
    out=['# Inputs of the return structure and its coordinate action','',
        'The [two presentations](ReturnComplexObject.lean#L49) and [scale relation](ReturnComplexStep.lean#L53) '
        'are included below with the remaining definitions and their transitive dependencies. '
        'The [audit](complex-audit.json) also records every proof dependency.','']
    body_names={n for n,b in a['bodies']}
    require({n.split('.')[-1] for n in body_names}==set(
        'Adjoint Agree Aligned ConstantRow Corner Covers Cube DistinctAxis Dual FlipLabel Grid IntrinsicSum KernelEdges LineMotion Links NormBelow NormLess NormTest Origin Plus ProbeHit ProjectivePairing ProjectivePlus ProjectiveScale ProjectiveTimes Radial Same SameProbes SameRow SquareValue Thin Times cs_add cs_conj cs_cube cs_eq cs_eval cs_face_neg cs_face_other cs_face_turn cs_face_valid cs_grid cs_inside cs_length cs_mul cs_neg cs_norm cs_object cs_one cs_pair cs_real cs_state cs_step cs_weight cs_zero dr_invariant form inverse lub_upper mc_hull mc_neg mc_point mc_pos mc_state mc_sum minus pairing pj_axis pj_base pj_bound pj_datum pj_fixes pj_law pj_one pj_pair pj_support plus pm_mul pm_raw po_flip po_neg po_other po_unit_row sc_base sc_pair sc_shift sc_turn sd_eq sd_extend sd_mul sd_rep sx_quiet times'.split()),'input definitions')
    def order(pair):
        return (0 if pair[0].endswith('.cs_object') else 1,pair[0])
    for n,b in sorted(a['bodies'],key=order):
        m,k,t=entries[n]
        out+=['## '+n.split('.')[-1],'','`'+m+'` · '+k,'','```lean',short(t),short(b),'```','']
    out += ['## Other declarations','']
    for n in sorted(set(a['basis'])-body_names):
        m,k,t=entries[n]
        out += ['* `'+n+'` · '+k+' in `'+m+'`']
        if n.endswith('.mk'):
            out+=['','```lean',short(t),'```','']
    return '\n'.join(out)+'\n'

def premises(d,entries):
    bodies=dict(d['bodies'])
    dat=set(d['datum'])
    statements={r['name'].removeprefix(NS):r['type'] for r in d['rows'] if r['is_theorem']}
    main=' '.join(statements['cs_datum'].split())
    require(main.startswith('∀ {X : Type} {Q : X → X → Prop}, '+NS+'pj_datum Q → ∃'), 'unexpected entry premise')
    require(dat<=set(d['basis']) and dat<=set(d['start']) and
        not ({'rf_solution','Start','hr_unbounded','rv_return','rv_closed','sd_fixed','hr_hit',
            'AxialPhase','Dual','Cube','cs_object','cs_step','cs_face_valid'} & {n.split('.')[-1] for n in dat}),
        'additional input in datum')
    out=['# What the formal datum supplies','',
        'The kernel signature below is the entry point. The only hypothesis after the type and relation parameters is `pj_datum Q`. '
        'Some implications and equivalences inside the conclusion describe precisely what further tests would suffice. '
        'A test described in that way has not been proved to hold for every input.','',
        '## Main theorem','','[Source](ReturnComplexDatum.lean#L'+str(next(i for i,l in enumerate((ROOT/"ReturnComplexDatum.lean").read_text().splitlines(),1) if l.startswith("theorem cs_datum ")))+')','','```lean',short(main),'```','',
        '## Dependency scopes','',
        'Each count is for its own transitive closure. These sets overlap. '
        'The first row expands the input definition. The others include proof terms.','',
        '| Scope | Declarations |','|---|---:|']
    for key,title in [('datum','Formal input'),('start','Main theorem'),('line','Changing face on the original labels'),
            ('weak','Scalar identities and inverse criterion'),('readings','Completed plane and both readings'),
            ('chain','Coordinates and representation tests'),('direct','All abstract roots')]:
        out += ['| '+title+' | '+str(len(d[key]))+' |']
    out += ['','## Completion conditions','',
        'The following tests identify where a condition enters. All three signatures are taken from the checked environment.','']
    for name in ('cs_neg_test','cs_frame_onto','cs_missing'):
        out += ['### '+name,'','```lean',short(statements[name]),'```','']
    out += ['## Definitions reached from the formal input','',
        'Each definition below is reached by unfolding the input alone. '
        'Short names are for readability. Full names and their exact owners appear in the [audit](complex-audit.json).','']
    for n in sorted(dat & bodies.keys(),key=lambda n:(n.split('.')[-1]!='pj_datum',n.split('.')[-1])):
        m,k,t=entries[n]
        out+=['### '+n.split('.')[-1],'','`'+m+'`','','```lean',short(t),short(bodies[n]),'```','']
    out+=['## Structures and remaining primitives','']
    for n in sorted(dat-bodies.keys()):
        m,k,t=entries[n]
        out+=['* `'+n+'` · '+k+' in `'+m+'`']
        if n.endswith('.mk'):
            out+=['','```lean',short(t),'```','']
    return '\n'.join(out)+'\n'

def check(write):
    sizes={"datum":52,"start":7290,"basis":145,"plain":49,"direct":7631,"chain":7500,"weak":1296,"operators":9739,"readings":1350,"line":7070}
    src,roots=assemble()
    for m in MODULES:
        source = (ROOT/(m+'.lean')).read_text()
        # All docstrings here are unnested and start on their own line.
        code = re.sub(r'^/-[-! ](?:(?!/-|-/).)*?-/$', '', source, flags=re.M|re.S)
        require('/-' not in code and '-/' not in code, m+' unsupported block comment')
        lines = code.splitlines()
        # The declared roots are the complete public source surface, including definitions.
        declared = [x.split()[1] for x in lines if x.startswith(('theorem ', 'def '))]
        require([NS+n for n in declared] == [n for n in roots if roots[n][0]==m], m+' root inventory')
        require(not any(re.search(r'^\s*(?:private |noncomputable |protected )?(?:axiom|opaque|unsafe|partial|lemma|instance|inductive|structure|class|abbrev|example)\b|\b(?:sorry|admit)\b', x)
                        for x in lines),m+' unexpected declarations or placeholders')
    log=(ROOT/'complex-replay.log').read_text().splitlines()
    d=json.loads((ROOT/'complex-audit.json').read_bytes())
    require(d['modules']==MODULES and src==(ROOT/'complex-input.txt').read_text() and sha(src.encode())==d['input_sha256']
        and d['parent_sha256']==DIGEST and log[0]=='Combined input '+d['input_sha256'],'combined source')
    require([m+'.lean' for m in MODULES] == sorted((p.name for p in ROOT.glob('ReturnComplex*.lean')),
            key=lambda n: MODULES.index(n[:-5])), 'module coverage')
    require({r['name']:[r['module'],r['kind']] for r in d['rows']}==roots and
        all(not r['axioms'] and r['type'] for r in d['rows']) and
        d['theorems']==sum(r['is_theorem'] for r in d['rows']) and
        len(d['rows'])==len(roots)==d['theorems']+23==196,'root declarations')
    require(all("'"+n+"' does not depend on any axioms" in log for n in roots),'printed axiom lists')
    entries={n:(m,k,s) for n,m,k,s in d['entries']}
    owners=set(d['owners'])
    counts=Counter(k for m,k,t in entries.values())
    require(len(entries)==len(d['entries'])==d['declarations'] and set(m for m,k,t in entries.values())==owners
        and d['proofs']==counts['theorem'] and not (set(counts)-{'theorem','definition','opaque','constructor','inductive','recursor'})
        and all(s.strip() for m,k,s in entries.values()),'submitted entries')
    require(len(d['generated'])==len(set(d['generated'])), 'duplicate recursors')
    require(len(d['basis'])==sizes['basis'] and len(d['bodies'])==93
        and not any(n.endswith('.script_sign_model') for n in entries),'incidence and model coverage')
    require(not counts['opaque'] and not any(n.startswith("Quot") for n in entries),'opaque or quotient')
    require(set(roots) <= entries.keys() and set(d['basis'])<=set(d['direct'])<=entries.keys()
        and {n for n,b in d['bodies']}<=set(d['basis']) and NS+'cs_object' in d['basis'] and
        set(roots)-set(d['direct'])=={NS+n for n in MODEL_ROOTS},'coverage of abstract results')
    require(set(roots).intersection(d['basis'])=={NS+n for n in
        'cs_state cs_eq cs_real cs_zero cs_one cs_add cs_neg cs_conj cs_mul cs_norm cs_pair cs_length cs_inside cs_eval cs_grid cs_cube cs_weight cs_step cs_face_neg cs_face_turn cs_face_other cs_face_valid cs_object'.split()},'local definitions')
    require(set(d['basis'])-{n for n,b in d['bodies']}==
        set('And And.intro Bool Bool.casesOn Bool.decEq Bool.decEq.match_1 Bool.false Bool.noConfusion Bool.noConfusionType Bool.rec Bool.true Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge Concise.NativeIncidenceDiagram.LocalBook.Profile.Bridge.mk Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation Concise.NativeIncidenceDiagram.LocalBook.Profile.Dilation.mk Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel.mk Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cartesian Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Cartesian.mk Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum.mk Decidable Decidable.casesOn Decidable.isFalse Decidable.isTrue Decidable.rec DecidableEq Eq Eq.ndrec Eq.rec Eq.refl Exists Exists.intro False Iff Iff.intro Ne Not Or Or.inl Or.inr PUnit PUnit.unit Prod Prod.fst Prod.mk Prod.snd Unit Unit.unit instDecidableEqBool ite rfl'.split()),'input primitives')
    for name,need in [
            ('datum','pj_datum pj_law pj_pair pj_axis pj_one pj_bound pj_support pj_base sc_base'),
            ('start','cs_datum cs_neg_test cs_face_single cs_object_read cs_face_ball cs_grid_total'),
            ('basis','cs_state cs_eq cs_real cs_zero cs_one cs_add cs_neg cs_conj cs_mul cs_norm cs_pair cs_length cs_inside cs_eval cs_grid cs_cube cs_weight cs_step cs_face_neg cs_face_turn cs_face_other cs_face_valid cs_object'),
            ('plain','cs_step cs_pair'),
            ('readings','cs_gram_identity cs_gram_equal cs_two_sections cs_step_section cs_step_pole cs_margin cs_hermitian cs_plane_anisotropic'),
            ('line','cs_object_read cs_object_turn cs_face_both cs_face_independent cs_face_single cs_face_valid_iff cs_face_ball cs_face_symmetries cs_face_involution cs_face_cycle'),
            ('weak','cs_inverse cs_anisotropic cs_norm_mul cs_star_mul cs_assoc cs_distrib cs_unit cs_cancel cs_neg_test'),
            ('chain','cs_chart_read cs_eval_graph cs_grid_inside cs_frame_read cs_frame_onto cs_datum'),
            ('operators','cs_examples cs_face_record cs_record cs_missing'),
            ('direct','cs_object_read cs_face_record cs_record cs_step_section cs_chart_read cs_frame_read cs_eval_joint cs_two_sections cs_gram_equal cs_anisotropic cs_inverse')]:
        reach=set(d[name])
        require(len(reach)==sizes[name] and {NS+n for n in need.split()}<=reach<=entries.keys(),
                name+' dependency scope')
        if name in ('weak','readings','datum','basis'):
            require(not any(n.split('.')[0] in {'Nat','Int','OfNat','Add','HAdd','Mul','HMul','HSub','Sub','Quot'} for n in reach), 'external arithmetic in geometric argument')
        if name in ('datum','plain'):
            require(not any(n.split('.')[0] in {'Bool','Nat','Int','OfNat','Add','HAdd','Decidable','Quot'} for n in reach), 'external operation in test')
        if name in ('datum','start','plain','basis','weak','chain','readings','line'):
            require(reach<=set(d['direct']),'concrete dependency in abstract proofs')
        if name in ('start','weak','chain','readings','line'):
            require(not {n.split('.')[-1] for n in reach} & set(
                'ge_second ge_strict cu_joint cu_with cu_without cu_floor hr_with hr_without hr_counter rv_counter mc_pair mc_first mc_second'.split()),
                'larger example in universal proof')
    for k in ('weak','readings','line'):
        require(not {NS+n for n in
            'dy_law dy_full dy_logic lim_strict lim_rise lim_ready lub_decided lub_complete hr_lpo hr_search hr_logic hr_class hr_counter hr_bounded pm_local rg_decays pm_monotone_search rv_return rv_closed'.split()}
            & set(d[k]), 'completeness, thermal or search dependency in '+k)
        require(not any(n.startswith(('Concise.FieldModel.','Concise.ClaudeModel.')) for n in d[k]), 'model in '+k)
    require(not {NS+n for n in 'hr_unbounded hr_single sd_mul sd_inv sd_no_shift hr_hit sd_fixed'.split()} & set(d['line']),
            'unneeded completion dependency in native reconstruction')
    require(not any(n.startswith(('Concise.FieldModel.','Concise.ClaudeModel.')) for n in d['direct'])
            and not {NS+'lim_codes',NS+'lim_listing',NS+'lim_equivalence',NS+'pm_local_iff'} & set(d['direct']),
            'external scalar enumeration in general results')
    require(not any(n.startswith(('Mathlib','Drk','Energy')) for n in owners|set(d['source_imports'])|entries.keys())
        and not {'Classical.choice','Quot.sound','propext','sorryAx'} & entries.keys()
        and set(d['excluded'])==set((ROOT/'forbidden.txt').read_text().split())
        and owners.isdisjoint(d['excluded']+['thermal.ThermalUnit','thermal.ReturnBudget']),'exclusions')
    require(d['imports']==d['trust']==0 and len(entries)+len(set(d['generated']))==d['checked'] and
        not set(d['generated']) & entries.keys() and 'Corrupted proof rejected' in log and
        'Checked '+str(d['checked'])+' declarations at trust level zero.' in log,'replay')
    require(all(any(l.startswith('Verified '+str(d['proofs'])+' '+s) for l in log)
        for s in ['verified-bit','first-step','finite-depth']),'proof recording')
    with tempfile.TemporaryDirectory() as tmp:
        with zipfile.ZipFile(ROOT/'ReturnSigned.zip') as z:
            z.extractall(tmp)
        subprocess.run([sys.executable,'-B','check_signed.py'], cwd=Path(tmp)/PREV, check=True)
    for f,s in [('complex-premises.md',premises(d,entries)),('complex-inventory.md',inventory(d)),('complex-inputs.md',basis(d,entries)),('complex-history.json',history(d))]:
        if write:
            (ROOT/f).write_text(s)
        require((ROOT/f).read_text()==s,f)
    manifest=''.join(sha((ROOT/f).read_bytes())+'  '+f+'\n' for f in sorted(FILES))
    if write:
        (ROOT/'SHA256SUMS').write_text(manifest)
    require(manifest==(ROOT/'SHA256SUMS').read_text(),'file hashes')
    print(f"Checked {len(roots)} roots and {len(entries)} submitted declarations including {d['proofs']} proofs.")
    print('The historical ledger retains 4,908 of 7,343 statements. 2,435 remain.')

def pack():
    path=ROOT/'ReturnComplex.zip'
    prefix='work-intrinsic-return-complex-states/'
    names=sorted(FILES+['SHA256SUMS'])
    with zipfile.ZipFile(path,'w',zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        for f in names:
            z.write(ROOT/f,prefix+f)
    with zipfile.ZipFile(path) as z:
        require(z.testzip() is None and z.namelist()==[prefix+f for f in names] and
            all(z.read(prefix+f)==(ROOT/f).read_bytes() for f in names),'archive integrity')
    print(len(names),'files',sha(path.read_bytes()),path.name)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--save',action='store_true',help='regenerate inventories and checksums')
    p.add_argument('--pack',action='store_true')
    args=p.parse_args()
    check(args.save)
    if args.pack:
        pack()

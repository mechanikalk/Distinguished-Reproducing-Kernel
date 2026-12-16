"""Offline audit and optional packaging. A new kernel check is replay_edge.py."""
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
from replay_edge import ROOT, PREV, DIGEST, NS, MODULES, MODEL_ROOTS, sha, assemble, require

FILES = ([m+'.lean' for m in MODULES] +
    'ReturnLocal.zip README.md replay_edge.py check_edge.py lean.sh lean_path.txt forbidden.txt '
    'edge-input.txt edge-replay.log edge-audit.json edge-inventory.md edge-inputs.md edge-premises.md edge-history.json'.split())

def history(a):
    with zipfile.ZipFile(ROOT/'ReturnLocal.zip') as z:
        prev=json.loads(z.read(PREV+'local-history.json'))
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
        'declarations, are in [edge-audit.json](edge-audit.json).', '']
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
    out=['# Local tests and their dependencies','',
        'The [formal input](ReturnEdgeDatum.lean) is expanded separately in the [premise audit](edge-premises.md). '
        'This file expands all local definitions including auxiliary predicates used during reconstruction. '
        'The [audit](edge-audit.json) records the complete dependency signatures.','']
    body_names={n for n,b in a['bodies']}
    require({n.split('.')[-1] for n in body_names}==set(
        'Aligned Chain LineMotion Origin ProbeHit Radial Same SameRow er_answers er_cell er_contact er_datum er_flow er_fresh er_guard er_keep er_match er_pairs er_process er_seed er_stage er_test er_trials er_walk ex_shift pj_axis rb_walk sc_pair sc_turn sx_next sx_quiet'.split()),'input definitions')
    def order(pair):
        return (0 if pair[0].endswith('.er_datum') else 1,pair[0])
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
    main=' '.join(statements['er_solution'].split())
    require(main.startswith('∀ {X : Type} {Q : X → X → Prop}, '+NS+'er_datum Q ↔ ∃'), 'unexpected entry premise')
    require(dat<=set(d['basis']) and dat<=set(d['start']) and
        not (set(('pj_datum pj_law pj_pair pj_base pj_one pj_bound pj_support Dilation SameProbes sc_shift '
            'Bridge rf_solution Start hr_unbounded rv_return rv_closed sd_fixed hr_hit AxialPhase Dual Cube '
            'po_neg po_other ProbeSum IntrinsicSum Thin cs_object cs_step cs_face_valid lm_echo lm_mobile lm_support lm_bound pj_axis tr_step sc_cycle rb_local ge_axis gr_return gr_base er_walk er_keep er_guard er_pairs er_flow er_trials').split())
            & {n.split('.')[-1] for n in dat}), 'additional input in datum')
    out=['# Which propositions follow from the datum?','',
        'The single predicate `er_datum Q` is an existence statement about reference marks and motions of a binary relation. '
        'Its mathematical conditions are expanded below. It is equivalent to the earlier `pj_datum Q`. '
        'The proof of equivalence uses the earlier development. The input definition uses none of its conclusions.','',
        '## Entry point','','[Source](ReturnEdgeDatum.lean)','','```lean',short(main),'```','',
        '## Dependency scopes','',
        'The counts are transitive and overlap. The first two rows expand definitions. '
        'The remaining rows include proofs. The three closed examples are outside the abstract scope.','',
        '| Scope | Declarations |','|---|---:|']
    for key,title in [('datum','Formal input'),('plain','Pointwise contact and eventual gain'),
            ('readings','Reconstructing the two-step diagrams'),('weak','Origin and angular return'),
            ('line','Reconstruction and row transfer'),('chain','Growth and stationary points'),
            ('start','Equivalence, recovered tables and marks'),('direct','All abstract results')]:
        out += ['| '+title+' | '+str(len(d[key]))+' |']
    for title,names in [
        ('Reconstruction','er_axis_of er_seed_origin er_one_time er_normalize er_diagram er_law'),
        ('Motion and actual expansion','er_dichotomy er_progress er_same_motion er_window er_growth'),
        ('Return and its reconstruction rules','er_joint er_projective er_equation er_unique er_record'),
        ('Counterexamples and limits','er_freeze er_no_match er_examples er_missing')]:
        out+=['','## '+title,'']
        for name in names.split():
            out += ['### '+name,'','```lean',short(statements[name]),'```','']
    out += ['## Definitions reached from the formal input','',
        'Each definition below is reached by unfolding the input alone. '
        'Short names are for readability. Full names and their exact owners appear in the [audit](edge-audit.json).','']
    for n in sorted(dat & bodies.keys(),key=lambda n:(n.split('.')[-1]!='er_datum',n.split('.')[-1])):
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
    sizes={"datum":34,"start":6890,"basis":46,"plain":25,"direct":6954,"chain":6447,"weak":211,"operators":9970,"readings":207,"line":6421}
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
    log=(ROOT/'edge-replay.log').read_text().splitlines()
    d=json.loads((ROOT/'edge-audit.json').read_bytes())
    require(d['modules']==MODULES and src==(ROOT/'edge-input.txt').read_text() and sha(src.encode())==d['input_sha256']
        and d['parent_sha256']==DIGEST and log[0]=='Combined input '+d['input_sha256'],'combined source')
    require([m+'.lean' for m in MODULES] == sorted((p.name for p in ROOT.glob('ReturnEdge*.lean')),
            key=lambda n: MODULES.index(n[:-5])), 'module coverage')
    require({r['name']:[r['module'],r['kind']] for r in d['rows']}==roots and
        all(not r['axioms'] and r['type'] for r in d['rows']) and
        d['theorems']==sum(r['is_theorem'] for r in d['rows']) and
        len(d['rows'])==len(roots)==d['theorems']+16==112,'root declarations')
    require(all("'"+n+"' does not depend on any axioms" in log for n in roots),'printed axiom lists')
    entries={n:(m,k,s) for n,m,k,s in d['entries']}
    owners=set(d['owners'])
    counts=Counter(k for m,k,t in entries.values())
    require(len(entries)==len(d['entries'])==d['declarations'] and set(m for m,k,t in entries.values())==owners
        and d['proofs']==counts['theorem'] and not (set(counts)-{'theorem','definition','opaque','constructor','inductive','recursor'})
        and all(s.strip() for m,k,s in entries.values()),'submitted entries')
    require(len(d['generated'])==len(set(d['generated'])), 'duplicate recursors')
    require(len(d['basis'])==sizes['basis'] and len(d['bodies'])==31
        and not any(n.endswith('.script_sign_model') for n in entries),'incidence and model coverage')
    require(not counts['opaque'] and not any(n.startswith("Quot") for n in entries),'opaque or quotient')
    require(set(roots) <= entries.keys() and set(d['basis'])<=set(d['direct'])<=entries.keys()
        and {n for n,b in d['bodies']}<=set(d['basis']) and NS+'er_datum' in d['basis'] and
        set(roots)-set(d['direct'])=={NS+n for n in MODEL_ROOTS},'coverage of abstract results')
    require(set(roots).intersection(d['basis'])=={NS+n for n in
        'er_walk er_cell er_trials er_keep er_guard er_match er_pairs er_contact er_answers er_stage er_seed er_flow er_fresh er_process er_test er_datum'.split()},'local definitions')
    require(set(roots).intersection(d['datum'])=={NS+n for n in
        'er_datum er_test er_process er_fresh er_answers er_contact'.split()},'formal input surface')
    require(set(d['basis'])-{n for n,b in d['bodies']}==
        set('And And.intro Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel.mk Eq Eq.refl Exists Exists.intro False Iff Iff.intro Not Or Or.inl Or.inr'.split()),'input primitives')
    for name,need in [
            ('basis','er_walk er_cell er_trials er_keep er_guard er_match er_pairs er_contact er_answers er_stage er_seed er_flow er_fresh er_process er_test er_datum'),
            ('datum','er_datum'),
            ('start','er_projective er_solution er_equation er_same_motion er_joint er_unique'),
            ('plain','er_answers er_fresh'),
            ('weak','er_seed_origin er_line_test er_one_line er_propagate er_one_time er_initial'),
            ('readings','er_positive er_normalize er_squares er_contact er_invariant er_diagram er_square'),
            ('line','er_recover er_law er_geometry er_rebuild er_marked'),
            ('chain','er_dichotomy er_freeze er_growth er_window er_never er_fresh_of'),
            ('operators','er_record er_no_match er_examples er_missing'),
            ('direct','er_progress er_joint er_record er_solution er_marked er_growth er_same_motion er_freeze')]:
        reach=set(d[name])
        require(len(reach)==sizes[name] and {NS+n for n in need.split()}<=reach<=entries.keys(),
                name+' dependency scope')
        if name in ('datum','plain','basis'):
            require(not any(n.split('.')[0] in {'Bool','Nat','Int','OfNat','Add','HAdd','Mul','HMul','HSub','Sub','Decidable','Quot'} for n in reach), 'external operation in test')
        if name!='operators':
            require(reach<=set(d['direct']),'concrete dependency in abstract proofs')
    require(not any(n.startswith(('Concise.FieldModel.','Concise.ClaudeModel.')) for n in d['direct']),
            'external model in general results')
    require(not ({NS+n for n in 'dy_full dy_law hr_bounded hr_hit hr_single hr_unbounded lim_rise lub_complete rg_decays sd_fixed sd_inv sd_mul sd_no_shift'.split()} & set(d['direct'])), 'completion or no-freeze tests in general proofs')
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
        with zipfile.ZipFile(ROOT/'ReturnLocal.zip') as z:
            z.extractall(tmp)
        subprocess.run([sys.executable,'-B','check_local.py'], cwd=Path(tmp)/PREV, check=True)
    for f,s in [('edge-premises.md',premises(d,entries)),('edge-inventory.md',inventory(d)),('edge-inputs.md',basis(d,entries)),('edge-history.json',history(d))]:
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
    path=ROOT/'ReturnEdge.zip'
    prefix='work-intrinsic-return-edge-return/'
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

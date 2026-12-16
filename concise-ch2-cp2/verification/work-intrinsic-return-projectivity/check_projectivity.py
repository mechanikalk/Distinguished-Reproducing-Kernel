"""Offline audit and optional packaging. A new kernel check is replay_projectivity.py."""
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
from replay_projectivity import ROOT, PREV, DIGEST, NS, MODULES, MODEL_ROOTS, sha, assemble, require

FILES = ([m+'.lean' for m in MODULES] +
    'ReturnDirection.zip README.md replay_projectivity.py check_projectivity.py lean.sh lean_path.txt forbidden.txt '
    'projectivity-input.txt projectivity-replay.log projectivity-audit.json projectivity-inventory.md projectivity-inputs.md projectivity-history.json'.split())

def history(a):
    with zipfile.ZipFile(ROOT/'ReturnDirection.zip') as z:
        prev=json.loads(z.read(PREV+'directions-history.json'))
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
        'declarations, are in [projectivity-audit.json](projectivity-audit.json).', '']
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
    out=['# Binary input to the reconstruction','',
        'This is the complete dependency list for the [marked condition](ReturnProjectivityLaw.lean#L41). '
        'The [geometric base](ReturnProjectivityReconstruct.lean#L41) and '
        '[upper bound](ReturnProjectivityBound.lean#L40) already yield the two formulas for every reply. '
        'The [lower bound](ReturnProjectivityBase.lean#L55) adds the stronger growth property.','',
        'The definition bodies are printed from Lean with namespace prefixes shortened. '
        'Constructor types are included for structures. The [audit](projectivity-audit.json) '
        'also gives dependency lists for the upper bound, the unmarked datum, the trial, '
        'the two-axis proof and the combined degree, reconstruction and growth proofs.','']
    body_names={n for n,b in a['bodies']}
    require({n.split('.')[-1] for n in body_names}==set(
        'Aligned Covers LineMotion Origin ProbeHit Radial Same SameProbes SameRow Thin dr_invariant pj_axis pj_base pj_bound pj_fixes pj_law pj_one pj_pair pj_support sc_base sc_pair sc_shift sc_turn sx_quiet'.split()),'input definitions')
    def order(pair):
        return (0 if pair[0].endswith('.pj_law') else 1,pair[0])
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

def check(write):
    src,roots=assemble()
    for m in MODULES:
        source = (ROOT/(m+'.lean')).read_text()
        # All docstrings here are unnested and start on their own line.
        code = re.sub(r'^/-[-!](?:(?!/-|-/).)*?-/$', '', source, flags=re.M|re.S)
        require('/-' not in code and '-/' not in code, m+' unsupported block comment')
        lines = code.splitlines()
        # The declared roots are the complete public source surface, including definitions.
        declared = [x.split()[1] for x in lines if x.startswith(('theorem ', 'def '))]
        require([NS+n for n in declared] == [n for n in roots if roots[n][0]==m], m+' root inventory')
        require(not any(re.search(r'^\s*(?:private |noncomputable |protected )?(?:axiom|opaque|unsafe|partial|lemma|instance|inductive|structure|class|abbrev|example)\b|\b(?:sorry|admit)\b', x)
                        for x in lines),m+' unexpected declarations or placeholders')
    log=(ROOT/'projectivity-replay.log').read_text().splitlines()
    d=json.loads((ROOT/'projectivity-audit.json').read_bytes())
    require(d['modules']==MODULES and src==(ROOT/'projectivity-input.txt').read_text() and sha(src.encode())==d['input_sha256']
        and d['parent_sha256']==DIGEST and log[0]=='Combined input '+d['input_sha256'],'combined source')
    require([m+'.lean' for m in MODULES] == sorted((p.name for p in ROOT.glob('ReturnProjectivity*.lean')),
            key=lambda n: MODULES.index(n[:-5])), 'module coverage')
    require({r['name']:[r['module'],r['kind']] for r in d['rows']}==roots and
        all(not r['axioms'] and r['type'] for r in d['rows']) and
        d['theorems']==sum(r['is_theorem'] for r in d['rows']) and
        len(d['rows'])==len(roots)==d['theorems']+11==85,'root declarations')
    require(all("'"+n+"' does not depend on any axioms" in log for n in roots),'printed axiom lists')
    entries={n:(m,k,s) for n,m,k,s in d['entries']}
    owners=set(d['owners'])
    counts=Counter(k for m,k,t in entries.values())
    require(len(entries)==len(d['entries'])==d['declarations'] and set(m for m,k,t in entries.values())==owners
        and d['proofs']==counts['theorem'] and not (set(counts)-{'theorem','definition','opaque','constructor','inductive','recursor'})
        and all(s.strip() for m,k,s in entries.values()),'submitted entries')
    require(len(d['generated'])==len(set(d['generated'])), 'duplicate recursors')
    require(len(d['basis'])==42 and len(d['bodies'])==24
        and not any(n.endswith('.script_sign_model') for n in entries),'incidence and model coverage')
    require(not counts['opaque'] and not any(n.startswith("Quot") for n in entries),'opaque or quotient')
    require(set(roots) <= entries.keys() and set(d['basis'])<=set(d['direct'])<=entries.keys()
        and {n for n,b in d['bodies']}<=set(d['basis']) and NS+'pj_law' in d['basis'] and
        set(roots)-set(d['direct'])=={NS+n for n in MODEL_ROOTS},'coverage of abstract results')
    require(set(roots).intersection(d['basis'])=={NS+n for n in
            'pj_pair pj_fixes pj_one pj_bound pj_axis pj_support pj_base pj_law'.split()},'binary test')
    profile='Concise.NativeIncidenceDiagram.LocalBook.Profile.'
    require(set(d['basis'])-{n for n,b in d['bodies']}==
        set('And And.intro Eq Eq.refl Exists Exists.intro False Iff Iff.intro Ne Not Or Or.inl Or.inr'.split()) |
        {profile+n for n in ['Dilation','Dilation.mk','Generation.Parallel','Generation.Parallel.mk']},
        'logical declarations and structures')
    for name,need,size in [
            ('basis','pj_law pj_base pj_bound pj_one pj_support pj_axis',42),
            ('plain','pj_bound pj_pair pj_fixes',26),
            ('weak','pj_datum pj_law pj_one pj_bound',52),
            ('chain','pj_trial',73),
            ('readings','pj_plane pj_transverse pj_quiet pj_axes pj_carry pj_bound',693),
            ('operators','pj_degree pj_start pj_growth pj_three_iff pj_bound_iff pj_plane pj_kernel_pair pj_span pj_commutative pj_accept',6393)]:
        reach=set(d[name])
        require(len(reach)==size and {NS+n for n in need.split()}<=reach<=set(d['direct']),
                name+' dependency scope')
        leaf={n.split('.')[-1] for n in reach}
        if name in ('basis','plain','weak','chain'):
            require(not leaf & set('Abelian Times Start Dual WholeComparison Spine Anchor Plus gr_return Cube Partners ReturnsAt Power power kernel fj_datum fj_twice fj_run fj_test gr_base ReadS ReadQ kp_answer ge_axis cl_full cl_bound cl_store cl_larger cl_star sx_next sc_read FullReply Expands Batch Field'.split()),
                name+' downstream assumptions')
        if name in ('basis','plain','weak'):
            require(not leaf & {'Trial','pj_trial','SaturatedRead','JointRead','JointTrack','JointStop','Scan','kp_seed'}
                and {'SameProbes','Dilation','Covers','Aligned'}<=leaf,name+' incidence and actions')
        if name=='plain':
            require(reach<=set(d['basis']) and not leaf & {'pj_base','pj_one','pj_axis','pj_support'},'upper bound')
        if name=='weak':
            require(set(d['basis'])<=reach and {'Bridge','DistinctAxis','po_other','IntrinsicSum'}<=leaf,'change of polarity')
        if name=='chain':
            require({'Trial','SaturatedRead','JointRead','JointTrack','JointStop','Scan','kp_seed'}<=leaf
                and not leaf & {'pj_bound','pj_three','pj_one'},'reply test')
        if name=='readings':
            require(not leaf & set('Times Abelian Start ReturnsAt gr_return cl_larger kp_answer fj_twice cl_full pj_one pj_three'.split())
                and {'Spine','Anchor','Slide','Trial'}<=leaf,'two-axis proof')
    require({NS+n for n in 'pj_again pj_record pj_selection pj_law pj_closed pj_real_closed pj_gap_closed pj_formulas pj_degree pj_cell_iff pj_readback pj_accept pj_return pj_angle'.split()}<=set(roots),'recovery')
    require(not any(n.startswith(('Concise.FieldModel.','Concise.ClaudeModel.')) for n in d['direct']), 'model in general result')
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
        with zipfile.ZipFile(ROOT/'ReturnDirection.zip') as z:
            z.extractall(tmp)
        subprocess.run([sys.executable,'-B','check_directions.py'], cwd=Path(tmp)/PREV, check=True)
    for f,s in [('projectivity-inventory.md',inventory(d)),('projectivity-inputs.md',basis(d,entries)),('projectivity-history.json',history(d))]:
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
    path=ROOT/'ReturnProjectivity.zip'
    prefix='work-intrinsic-return-projectivity/'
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

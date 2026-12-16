"""Offline audit and optional packaging. A new kernel check is replay_forced.py."""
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
from replay_forced import ROOT, PREV, DIGEST, NS, MODULES, MODEL_ROOTS, sha, assemble, require

FILES = ([m+'.lean' for m in MODULES] +
    'ReturnPolarity.zip README.md replay_forced.py check_forced.py lean.sh lean_path.txt forbidden.txt '
    'forced-input.txt forced-replay.log forced-audit.json forced-inventory.md forced-inputs.md forced-history.json'.split())

def history(a):
    with zipfile.ZipFile(ROOT/'ReturnPolarity.zip') as z:
        prev=json.loads(z.read(PREV+'polarity-history.json'))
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
        'declarations, are in [forced-audit.json](forced-audit.json).', '']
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
    out=['# Inputs to the simultaneous return condition','',
        'The [condition](ReturnForcedTurn.lean#L76) uses a binary relation, axial representatives and a motion moving one row. '
        'The definitions below are obtained by traversing types and values, starting at `fj_datum`. '
        'The paired motions, contact alternatives, angular walks and crosses all have content. '
        'An empty axiom list does not discharge a theorem argument.','',
        'The complete dependency list has '+str(len(a['basis']))+' entries including '
        +str(len(a['bodies']))+' project definitions. '
        'Long names are shortened here for readability. See [the audit](forced-audit.json) for full names.','']
    body_names={n for n,b in a['bodies']}
    require(body_names=={n for n in a['basis'] if n.startswith('Concise.') and
        entries[n][1]=='definition'},'operation definition coverage')
    expected = set(('Aligned ge_axis ge_cross ge_walk sc_pair sx_next sx_quiet fj_trial fj_datum '
        'LineMotion SameRow Origin Radial Same').split())
    require({n.split('.')[-1] for n in body_names}==expected, 'joint definitions')
    structures={'Concise.NativeIncidenceDiagram.LocalBook.Profile.'+s
                for s in ['Bridge','Generation.Parallel']}
    require({n for n in a['basis'] if n.startswith('Concise.')}-body_names==
        structures|{n+'.mk' for n in structures}, 'other project inputs')
    require({n for n in a['basis'] if not n.startswith('Concise.')}==set(
        'And Eq Exists False Iff Not Or And.intro Eq.refl Exists.intro Iff.intro Or.inl Or.inr'.split()),
        'logical inputs')
    require(not {'ReadS','Temperature','Response','ca_leg','fr_progress','fr_min','ReturnsAt',
        'ir_datum','cl_full','Start','ordered_phase','Dual','Partners','Power','Cube','inverse','times',
        'SurveyInput','OrbitReturn','Projective','Plus','Times','kc_trial','kc_product','sh_table',
        'WholeComparison','kp_seed','kp_keep','ptl_cells','Thin','tr_step','ex_joint','tr_mark','ct_axis','ex_plane','gr_return','tr_plane','tr_joint','FullReply','Abelian','sc_cycle','sc_read','gr_base','ex_shift','fj_base','po_datum'} & {n.split('.')[-1] for n in a['basis']},
        'unintended downstream input')
    def order(pair):
        n=pair[0]
        return (0 if n.endswith('.fj_datum') else 1 if n.endswith('.fj_trial') else 2,n)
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
    log=(ROOT/'forced-replay.log').read_text().splitlines()
    d=json.loads((ROOT/'forced-audit.json').read_bytes())
    require(d['modules']==MODULES and src==(ROOT/'forced-input.txt').read_text() and sha(src.encode())==d['input_sha256']
        and d['parent_sha256']==DIGEST and log[0]=='Combined input '+d['input_sha256'],'combined source')
    require([m+'.lean' for m in MODULES] == sorted((p.name for p in ROOT.glob('ReturnForced*.lean')),
            key=lambda n: MODULES.index(n[:-5])), 'module coverage')
    require({r['name']:[r['module'],r['kind']] for r in d['rows']}==roots and
        all(not r['axioms'] and r['type'] for r in d['rows']) and
        d['theorems']==sum(r['is_theorem'] for r in d['rows']) and
        len(d['rows'])==len(roots)==d['theorems']+11==135,'root declarations')
    require(all("'"+n+"' does not depend on any axioms" in log for n in roots),'printed axiom lists')
    entries={n:(m,k,s) for n,m,k,s in d['entries']}
    owners=set(d['owners'])
    counts=Counter(k for m,k,t in entries.values())
    require(len(entries)==len(d['entries'])==d['declarations'] and set(m for m,k,t in entries.values())==owners
        and d['proofs']==counts['theorem'] and not (set(counts)-{'theorem','definition','opaque','constructor','inductive','recursor'})
        and all(s.strip() for m,k,s in entries.values()),'submitted entries')
    require(len(d['generated'])==len(set(d['generated'])), 'duplicate recursors')
    require(len(d['basis'])==31 and len(d['bodies'])==14
        and not any(n.endswith('.script_sign_model') for n in entries),'incidence and model coverage')
    require(not counts['opaque'] and not any(n.startswith("Quot") for n in entries),'opaque or quotient')
    require(set(roots) <= entries.keys() and set(d['basis'])<=set(d['direct'])<=entries.keys()
        and {n for n,b in d['bodies']}<=set(d['basis']) and NS+'fj_datum' in d['basis'] and
        set(roots)-set(d['direct'])=={NS+n for n in MODEL_ROOTS},'coverage of abstract results')
    require(set(roots).intersection(d['basis'])=={NS+'fj_datum', NS+'fj_trial'},'joint input')
    for name,need,size in [
            ('plain','fj_twice sc_pair',19),
            ('weak','fj_cell kp_seed',73),
            ('chain','fj_eval fj_test fj_run cl_larger cl_store sh_table ir_carry kp_seed',102),
            ('readings','fj_turn fj_swap_turn fj_merge fj_base fj_addition fj_normal fj_split ge_axis',434),
            ('operators','fj_selection fj_repeat fj_solution fj_raw_criterion fj_ratio_abelian fj_free_shift fj_turn kp_every',6253)]:
        reach=set(d[name])
        require(len(reach)==size and {NS+n for n in need.split()}<=reach<=set(d['direct']),
                name+' dependency scope')
        leaf={n.split('.')[-1] for n in reach}
        if name in ('plain','weak','chain'):
            require(not leaf & set('Abelian FullReply Times Start Dual WholeComparison tr_chart tr_joint ex_plane tr_mark Spine Anchor Plus tr_plane ir_table sc_cycle gr_return ex_joint Cube Partners ReturnsAt Power power kernel fj_datum gr_base ReadS ReadQ kp_answer ge_axis'.split()),
                name+' downstream assumptions')
        if name in ('plain','weak'):
            require('cl_larger' not in leaf, name+' growth')
        if name in ('weak','chain'):
            require({'Trial','SaturatedRead','JointRead','Batch'} <= leaf,name+' missing evaluation')
        if name=='readings':
            require(not leaf & set('gr_base gr_return Start Dual WholeComparison cl_larger kp_answer'.split())
                and {'IntrinsicSum','Bridge'} <= leaf,'transverse turn input')
    require({NS+n for n in 'fj_free_shift fj_turn fj_swap_turn fj_merge fj_ratio_conflict fj_answers fj_raw_criterion fj_criterion fj_selection fj_gap fj_weak fj_repeat fj_solution fj_closed fj_gap_closed fj_record fj_again fj_cell_iff'.split()}<=set(roots), 'recovery')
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
        with zipfile.ZipFile(ROOT/'ReturnPolarity.zip') as z:
            z.extractall(tmp)
        subprocess.run([sys.executable,'-B','check_polarity.py'], cwd=Path(tmp)/PREV, check=True)
    for f,s in [('forced-inventory.md',inventory(d)),('forced-inputs.md',basis(d,entries)),('forced-history.json',history(d))]:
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
    path=ROOT/'ReturnForced.zip'
    prefix='work-intrinsic-return-forced/'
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

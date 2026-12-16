"""Offline audit and optional packaging. A new kernel check is replay_directions.py."""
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
from replay_directions import ROOT, PREV, DIGEST, NS, MODULES, MODEL_ROOTS, sha, assemble, require

FILES = ([m+'.lean' for m in MODULES] +
    'ReturnInterior.zip README.md replay_directions.py check_directions.py lean.sh lean_path.txt forbidden.txt '
    'directions-input.txt directions-replay.log directions-audit.json directions-inventory.md directions-inputs.md directions-history.json'.split())

def history(a):
    with zipfile.ZipFile(ROOT/'ReturnInterior.zip') as z:
        prev=json.loads(z.read(PREV+'interior-history.json'))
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
        'declarations, are in [directions-audit.json](directions-audit.json).', '']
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
    out=['# The fixed direction test','',
        'The [restricted test](ReturnDirectionTurns.lean#L63) uses the ternary table, its '
        'incidence relation, and the effect of relabelling rows and columns separately. '
        'The [equivalence to full growth](ReturnDirectionTurns.lean#L86) needs the table to return. '
        'The [unmarked condition](ReturnDirectionFixed.lean#L40) spells out that separate input.','',
        'These names and definition bodies come from tracing types and values starting at '
        '`dr_test`. The [audit](directions-audit.json) also traces `dr_pair`, `dr_law`, '
        '`dr_spectral`, `dr_pairing` and the kernel selection theorems.','']
    body_names={n for n,b in a['bodies']}
    require({n.split('.')[-1] for n in body_names}==set(
        'dr_test dr_turn dr_invariant dr_action Covers Links KernelEdges ConstantRow Origin Radial Aligned SameRow'.split()),'input definitions')
    def order(pair):
        return (0 if pair[0].endswith('.dr_test') else 1,pair[0])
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
    log=(ROOT/'directions-replay.log').read_text().splitlines()
    d=json.loads((ROOT/'directions-audit.json').read_bytes())
    require(d['modules']==MODULES and src==(ROOT/'directions-input.txt').read_text() and sha(src.encode())==d['input_sha256']
        and d['parent_sha256']==DIGEST and log[0]=='Combined input '+d['input_sha256'],'combined source')
    require([m+'.lean' for m in MODULES] == sorted((p.name for p in ROOT.glob('ReturnDirection*.lean')),
            key=lambda n: MODULES.index(n[:-5])), 'module coverage')
    require({r['name']:[r['module'],r['kind']] for r in d['rows']}==roots and
        all(not r['axioms'] and r['type'] for r in d['rows']) and
        d['theorems']==sum(r['is_theorem'] for r in d['rows']) and
        len(d['rows'])==len(roots)==d['theorems']+9==68,'root declarations')
    require(all("'"+n+"' does not depend on any axioms" in log for n in roots),'printed axiom lists')
    entries={n:(m,k,s) for n,m,k,s in d['entries']}
    owners=set(d['owners'])
    counts=Counter(k for m,k,t in entries.values())
    require(len(entries)==len(d['entries'])==d['declarations'] and set(m for m,k,t in entries.values())==owners
        and d['proofs']==counts['theorem'] and not (set(counts)-{'theorem','definition','opaque','constructor','inductive','recursor'})
        and all(s.strip() for m,k,s in entries.values()),'submitted entries')
    require(len(d['generated'])==len(set(d['generated'])), 'duplicate recursors')
    require(len(d['basis'])==25 and len(d['bodies'])==12
        and not any(n.endswith('.script_sign_model') for n in entries),'incidence and model coverage')
    require(not counts['opaque'] and not any(n.startswith("Quot") for n in entries),'opaque or quotient')
    require(set(roots) <= entries.keys() and set(d['basis'])<=set(d['direct'])<=entries.keys()
        and {n for n,b in d['bodies']}<=set(d['basis']) and NS+'dr_test' in d['basis'] and
        set(roots)-set(d['direct'])=={NS+n for n in MODEL_ROOTS},'coverage of abstract results')
    require(set(roots).intersection(d['basis'])=={NS+n for n in
            'dr_test dr_turn dr_action dr_invariant'.split()},'fixed direction test')
    require(set(d['basis'])-{n for n,b in d['bodies']}==
        set('And And.intro Eq Eq.refl Exists Exists.intro False Iff Iff.intro Not Or Or.inl Or.inr'.split()),
        'logical declarations')
    for name,need,size in [
            ('plain','dr_pair',8),
            ('weak','dr_law dr_test dr_turn dr_invariant dr_action',82),
            ('chain','dr_spectral dr_pair dr_invariant',24),
            ('readings','dr_pairing dr_add dr_probe dr_match dr_rigid dr_no_twist dr_roots',2737),
            ('operators','dr_kernels dr_joint dr_eigen dr_selection dr_swap_pair dr_iff dr_polar_test dr_signed dr_test_full dr_quadratic',6477)]:
        reach=set(d[name])
        require(len(reach)==size and {NS+n for n in need.split()}<=reach<=set(d['direct']),
                name+' dependency scope')
        leaf={n.split('.')[-1] for n in reach}
        if name in ('plain','weak','chain'):
            require(not leaf & set('Abelian Times Start Dual WholeComparison tr_chart tr_joint ex_plane tr_mark Spine Anchor Plus tr_plane ir_table sc_cycle gr_return ex_joint Cube Partners ReturnsAt Power power kernel fj_datum fj_twice fj_run fj_test gr_base ReadS ReadQ kp_answer ge_axis cl_full cl_bound cl_store cl_larger cl_star'.split()),
                name+' downstream assumptions')
        if name=='weak':
            require({'Trial','SaturatedRead','JointRead','JointTrack','JointStop','Scan','Batch',
                'FullReply','Expands'}<=leaf and 'kp_seed' not in leaf,'one-table test')
        if name=='chain':
            require({'Covers','Links','Aligned','Radial','Origin','SameRow'}<=leaf and
                not leaf & {'FullReply','Expands','UnitInterior','Trial','JointRead'},'symmetry inputs')
        if name=='readings':
            require(not leaf & set('gr_base gr_return cl_larger kp_answer fj_twice ge_axis it_law it_step it_run cl_full dr_spectral'.split())
                and {'IntrinsicSum','ReturnsAt','Times','Plus'} <= leaf,'pairing recovery')
    require({NS+n for n in 'dr_quarter_cycle dr_real_closed dr_closed dr_gap_closed dr_fourth_closed dr_restricted dr_thermal dr_polar_test dr_mutual dr_partners dr_record dr_joint dr_kernels dr_calibration'.split()}<=set(roots),'recovery')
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
        with zipfile.ZipFile(ROOT/'ReturnInterior.zip') as z:
            z.extractall(tmp)
        subprocess.run([sys.executable,'-B','check_interior.py'], cwd=Path(tmp)/PREV, check=True)
    for f,s in [('directions-inventory.md',inventory(d)),('directions-inputs.md',basis(d,entries)),('directions-history.json',history(d))]:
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
    path=ROOT/'ReturnDirection.zip'
    prefix='work-intrinsic-return-directions/'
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

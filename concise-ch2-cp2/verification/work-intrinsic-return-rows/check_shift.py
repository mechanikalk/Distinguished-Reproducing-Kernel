"""Offline audit and optional packaging. A new kernel check is replay_shift.py."""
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
from replay_shift import ROOT, PREV, DIGEST, NS, MODULES, MODEL_ROOTS, sha, assemble, require

FILES = ([m+'.lean' for m in MODULES] +
    'ReturnCut.zip README.md replay_shift.py check_shift.py lean.sh lean_path.txt forbidden.txt '
    'shift-input.txt shift-replay.log shift-audit.json shift-inventory.md shift-inputs.md shift-history.json'.split())

def history(a):
    with zipfile.ZipFile(ROOT/'ReturnCut.zip') as z:
        prev=json.loads(z.read(PREV+'cut-history.json'))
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
        'declarations, are in [shift-audit.json](shift-audit.json).', '']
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
    out=['# The row construction and its inputs','',
        'The [operation](ReturnShiftTest.lean) reads one table and selects a new table from its outputs. '
        'The definitions below are obtained by traversing types and values, starting at `sh_table`. '
        'The equivalence theorems apply on the geometric charts specified in their statements. '
        'An empty axiom list does not discharge a theorem argument.','',
        'The complete dependency list has '+str(len(a['basis']))+' entries including '
        +str(len(a['bodies']))+' project definitions. '
        'Long names are shortened here for readability. See [the audit](shift-audit.json) for full names.','']
    body_names={n for n,b in a['bodies']}
    require(body_names=={n for n in a['basis'] if n.startswith('Concise.') and
        entries[n][1]=='definition'},'operation definition coverage')
    require({'sh_table','sh_probe','sh_keep','Links','KernelEdges','IntrinsicSum','ConstantRow','Origin','Radial','Same'}==
        {n.split('.')[-1] for n in body_names}, 'operation inputs')
    require({n for n in a['basis'] if n.startswith('Concise.')}-body_names==
        {'Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum',
         'Concise.NativeIncidenceDiagram.LocalBook.Profile.ProbeSum.mk'},'other project inputs')
    require(not {'ReadS','Temperature','Response','ca_leg','fr_progress','fr_min','ReturnsAt',
        'ir_datum','cl_full','Start','ordered_phase','Dual','Partners','Power','Cube','inverse','times','SurveyInput','OrbitReturn','Projective','Plus','Times','kc_trial','kc_product','sh_bin'} & {n.split('.')[-1] for n in a['basis']},
        'unintended downstream input')
    def order(pair):
        n=pair[0]
        return (0 if n.endswith('.sh_table') else 1 if n.endswith('.sh_probe') else 2,n)
    for n,b in sorted(a['bodies'],key=order):
        m,k,t=entries[n]
        out+=['## '+n.split('.')[-1],'','`'+m+'` · '+k,'','```lean',short(t),short(b),'```','']
    out += ['## Other declarations','']
    for n in sorted(set(a['basis'])-body_names):
        m,k,t=entries[n]
        out += ['* `'+n+'` · '+k+' in `'+m+'`']
        if n.endswith('ProbeSum.mk'):
            out+=['','```lean',short(t),'```','']
    return '\n'.join(out)+'\n'

def check(write):
    src,roots=assemble()
    for m in MODULES:
        source = (ROOT/(m+'.lean')).read_text()
        # All docstrings here are unnested and start on their own line.
        code = re.sub(r'^/--(?:(?!/-|-/).)*?-/$', '', source, flags=re.M|re.S)
        require('/-' not in code and '-/' not in code, m+' unsupported block comment')
        lines = code.splitlines()
        # The declared roots are the complete public source surface, including definitions.
        declared = [x.split()[1] for x in lines if x.startswith(('theorem ', 'def '))]
        require([NS+n for n in declared] == [n for n in roots if roots[n][0]==m], m+' root inventory')
        require(not any(re.search(r'^\s*(?:private |noncomputable |protected )?(?:axiom|opaque|unsafe|partial|lemma|instance|inductive|structure|class|abbrev|example)\b|\b(?:sorry|admit)\b', x)
                        for x in lines),m+' unexpected declarations or placeholders')
    log=(ROOT/'shift-replay.log').read_text().splitlines()
    d=json.loads((ROOT/'shift-audit.json').read_bytes())
    require(d['modules']==MODULES and src==(ROOT/'shift-input.txt').read_text() and sha(src.encode())==d['input_sha256']
        and d['parent_sha256']==DIGEST and log[0]=='Combined input '+d['input_sha256'],'combined source')
    require([m+'.lean' for m in MODULES] == sorted((p.name for p in ROOT.glob('ReturnShift*.lean')),
            key=lambda n: MODULES.index(n[:-5])), 'module coverage')
    require({r['name']:[r['module'],r['kind']] for r in d['rows']}==roots and
        all(not r['axioms'] and r['type'] for r in d['rows']) and
        d['theorems']==sum(r['is_theorem'] for r in d['rows']) and
        len(d['rows'])==len(roots)==d['theorems']+4==88,'root declarations')
    require(all("'"+n+"' does not depend on any axioms" in log for n in roots),'printed axiom lists')
    entries={n:(m,k,s) for n,m,k,s in d['entries']}
    owners=set(d['owners'])
    counts=Counter(k for m,k,t in entries.values())
    require(len(entries)==len(d['entries'])==d['declarations'] and set(m for m,k,t in entries.values())==owners
        and d['proofs']==counts['theorem'] and not (set(counts)-{'theorem','definition','opaque','constructor','inductive','recursor'})
        and all(s.strip() for m,k,s in entries.values()),'submitted entries')
    require(len(d['generated'])==len(set(d['generated'])), 'duplicate recursors')
    require(len(d['basis'])==25 and len(d['bodies'])==10
        and not any(n.endswith('.script_sign_model') for n in entries),'narrow construction and model')
    require(not counts['opaque'] and not any(n.startswith("Quot") for n in entries),'opaque or quotient')
    require(set(roots) <= entries.keys() and set(d['basis'])<=set(d['direct'])<=entries.keys()
        and {n for n,b in d['bodies']}<=set(d['basis']) and NS+'sh_table' in d['basis'] and
        set(roots)-set(d['direct'])=={NS+n for n in MODEL_ROOTS},'coverage of abstract results')
    require(set(roots).intersection(d['basis'])=={NS+'sh_table', NS+'sh_probe', NS+'sh_keep'},'table input')
    for name,need in [
            ('plain','sh_keep'),
            ('readings','sh_force sh_two_iff sh_cross sh_finite sh_pin_row'),
            ('weak','sh_exact sh_pre sh_profile sh_force sh_same'),
            ('chain','sh_involution sh_reverse sh_partner sh_reverse_profile sh_back sh_old_both'),
            ('operators','sh_once sh_derive sh_diagonal_stop sh_partner kc_product_iff kc_reciprocal')]:
        reach=set(d[name])
        require({NS+n for n in need.split()}<=reach<=set(d['direct']),name+' dependency scope')
        if name in ('readings','plain','weak','chain','operators'):
            require(not {n.split('.')[-1] for n in reach} & set(
                'ptl_example ptl_gap ptl_solution dg_force dg_budget dg_checked ptl_cells ir_datum sc_cycle sc_repeat cl_full ca_sentence ca_force ordered_products fr_skew fr_progress fr_decompose'.split()),name+' downstream use')
    require({NS+n for n in 'sh_select sh_record sh_counter sh_bin_run sh_all_metric sh_unmarked sh_period sh_joint sh_symmetry sh_base kc_ball'.split()}<=set(d['direct']), 'recovery')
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
        with zipfile.ZipFile(ROOT/'ReturnCut.zip') as z:
            z.extractall(tmp)
        subprocess.run([sys.executable,'-B','check_cut.py'], cwd=Path(tmp)/PREV, check=True)
    for f,s in [('shift-inventory.md',inventory(d)),('shift-inputs.md',basis(d,entries)),('shift-history.json',history(d))]:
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
    path=ROOT/'ReturnShift.zip'
    prefix='work-intrinsic-return-rows/'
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

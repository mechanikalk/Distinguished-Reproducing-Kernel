"""Offline audit and optional packaging. A new kernel check is replay_diagonal.py."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
import zipfile
import textwrap
from replay_diagonal import ROOT, PREV, DIGEST, NS, MODULES, MODEL_ROOTS, sha, assemble, require

SUPPLEMENT = ['legacy/'+n for n in ('Boundary.lean README.md check_legacy.py legacy-audit.json '
    'legacy-input.txt legacy-replay.log replay_legacy.py').split()]
SUPPLEMENT += ['types/'+n for n in 'README.md Repairs.lean Bridge.lean Contact.lean Polynomial.lean Residual.lean Focus.lean Language.lean Survey.lean replay.py types-audit.json'.split()]
FILES = ([m+'.lean' for m in MODULES] + SUPPLEMENT +
    'ReturnLanguage.zip README.md replay_diagonal.py check_diagonal.py lean.sh lean_path.txt forbidden.txt '
    'diagonal-input.txt diagonal-replay.log diagonal-audit.json diagonal-inventory.md diagonal-inputs.md diagonal-history.json'.split())

def history(a):
    with zipfile.ZipFile(ROOT/'ReturnLanguage.zip') as z:
        prev=json.loads(z.read(PREV+'language-history.json'))
    require(json.loads((ROOT/'legacy/legacy-audit.json').read_bytes())['newly_proved']==[],
            'historical credit')
    require(json.loads((ROOT/'types/types-audit.json').read_bytes())['newly_proved']==[],
            'historical type credit')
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
        'declarations, are in [diagonal-audit.json](diagonal-audit.json).', '']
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
    out=['# Incidence inputs for evaluation with a common unit','',
        'Lean follows both types and values from `dg_base`. The resulting '+str(len(a['basis']))+
        ' declarations include core logic. Here are the '+str(len(a['bodies']))+
        ' project definitions and the type and constructor of the parallel motion structure. The two marks are parameters shared by its clauses. '
        'Long namespaces are shortened. '
        'The complete names and dependency types appear in [diagonal-audit.json](diagonal-audit.json).','']
    def order(pair):
        n=pair[0]
        return (0 if n.endswith('.dg_base') else 1 if n.endswith('.sc_base') else 2,n)
    for n,b in sorted(a['bodies'],key=order):
        m,k,t=entries[n]
        out+=['## '+n.split('.')[-1], '', '`'+m+'` · '+k, '', '```lean',short(t),short(b),'```','']
    logical = {n for n in a['basis'] if not n.startswith('Concise.')}
    structures = [n for n in a['basis'] if n.startswith('Concise.') and n not in {b for b,_ in a['bodies']}]
    name='Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation.Parallel'
    require(set(structures)=={name,name+'.mk'},'input scope')
    for n in structures:
        m,k,t=entries[n]
        out+=['## '+n.split('Generation.')[-1], '', '`'+m+'` · '+k,'','```lean',short(t),'```','']
    require({NS+'dg_uniform', NS+'dg_run'}<=set(a['plain']), 'measured unit')
    require({n.split('.')[-1] for n,b in a['bodies']}==set((
        'Origin Radial Same SameRow Thin ProbeHit Aligned LineMotion dg_base sc_base sc_pair sc_read sc_shift sc_turn sx_next sx_quiet').split()),'incidence definitions')
    require(logical==set('And Eq Exists False Iff Ne Not Or And.intro Eq.refl Exists.intro Iff.intro Or.inl Or.inr'.split()), 'logic in the input')
    return '\n'.join(out)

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
    log=(ROOT/'diagonal-replay.log').read_text().splitlines()
    d=json.loads((ROOT/'diagonal-audit.json').read_bytes())
    require(d['modules']==MODULES and src==(ROOT/'diagonal-input.txt').read_text() and sha(src.encode())==d['input_sha256']
        and d['parent_sha256']==DIGEST and log[0]=='Combined input '+d['input_sha256'],'combined source')
    require([m+'.lean' for m in MODULES] == sorted((p.name for p in ROOT.glob('ReturnDiagonal*.lean')),
            key=lambda n: MODULES.index(n[:-5])), 'module coverage')
    require({r['name']:[r['module'],r['kind']] for r in d['rows']}==roots and
        all(not r['axioms'] and r['type'] for r in d['rows']) and
        d['theorems']==sum(r['is_theorem'] for r in d['rows']) and
        len(d['rows'])==len(roots)==d['theorems']+5==35,'root declarations')
    require(all("'"+n+"' does not depend on any axioms" in log for n in roots),'printed axiom lists')
    entries={n:(m,k,s) for n,m,k,s in d['entries']}
    owners=set(d['owners'])
    counts=Counter(k for m,k,t in entries.values())
    require(len(entries)==len(d['entries'])==d['declarations'] and set(m for m,k,t in entries.values())==owners
        and d['proofs']==counts['theorem'] and not (set(counts)-{'theorem','definition','opaque','constructor','inductive','recursor'})
        and all(s.strip() for m,k,s in entries.values()),'submitted entries')
    require(len(d['generated'])==len(set(d['generated'])), 'duplicate recursors')
    require(not counts['opaque'] and not any(n.startswith("Quot") for n in entries),'opaque or quotient')
    require(set(roots) <= entries.keys() and set(d['basis'])<=set(d['direct'])<=entries.keys()
        and {n for n,b in d['bodies']}<=set(d['basis']) and NS+'dg_base' in d['basis'] and
        set(roots)-set(d['direct'])=={NS+n for n in MODEL_ROOTS},'coverage of abstract results')
    require(set(roots).intersection(d['basis'])=={NS+'dg_base'},'geometric input')
    for name,need in [
            ('readings','dg_evaluation dg_one_spread dg_one_quadrance dg_diagonal dg_incident dg_compare'),
            ('weak','dg_representation dg_start dg_base dg_uniform_iff'),
            ('chain','dg_uniform_iff dg_progress dg_every dg_read'),
            ('operators','dg_force dg_scale dg_budget_iff dg_surplus dg_large dg_zero dg_bound dg_alternative dg_le')]:
        reach=set(d[name])
        require({NS+n for n in need.split()}<=reach<=set(d['direct']),name+' dependency scope')
        if name in ('readings','chain','weak'):
            require(not {n.split('.')[-1] for n in reach} & set(
                'ptl_example ptl_gap ptl_solution dg_force dg_budget dg_checked ptl_cells ir_datum sc_cycle sc_repeat cl_full'.split()),name+' downstream use')
    require({NS+n for n in 'ptl_two ptl_loop dg_record dg_inverse dg_distinction'.split()}<=set(d['direct']), 'recovery')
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
    subprocess.run([sys.executable,'-B','legacy/check_legacy.py'],cwd=ROOT,check=True)
    subprocess.run([sys.executable,'-B','types/replay.py'],cwd=ROOT,check=True)
    for f,s in [('diagonal-inventory.md',inventory(d)),('diagonal-inputs.md',basis(d,entries)),('diagonal-history.json',history(d))]:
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
    path=ROOT/'ReturnDiagonal.zip'
    prefix='work-intrinsic-return-diagonal/'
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

"""Offline audit and optional packaging. A new kernel check is replay_focus.py."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
import zipfile
import textwrap
from replay_focus import ROOT, PREV, DIGEST, NS, MODULES, MODEL_ROOTS, sha, assemble, require

SUPPLEMENT = ['legacy/'+n for n in ('Boundary.lean README.md check_legacy.py legacy-audit.json '
    'legacy-input.txt legacy-replay.log replay_legacy.py').split()]
SUPPLEMENT += ['types/'+n for n in 'README.md Repairs.lean Bridge.lean Contact.lean Polynomial.lean Residual.lean Focus.lean replay.py types-audit.json'.split()]
FILES = ([m+'.lean' for m in MODULES] + SUPPLEMENT +
    'ReturnResidual.zip README.md replay_focus.py check_focus.py lean.sh lean_path.txt forbidden.txt PointCheck.inc point_formula.py point-sentence.json '
    'focus-input.txt focus-replay.log focus-audit.json focus-inventory.md focus-inputs.md focus-history.json'.split())

def history(a):
    with zipfile.ZipFile(ROOT/'ReturnResidual.zip') as z:
        prev=json.loads(z.read(PREV+'residual-history.json'))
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
        'declarations, are in [focus-audit.json](focus-audit.json).', '']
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
    out=['# Incidence inputs for the local return','',
        'Lean follows both types and values from `fc_sentence`. The resulting '+str(len(a['basis']))+
        ' declarations include core logic. Here are the '+str(len(a['bodies']))+
        ' project definitions. The two marks are bound within the sentence. '
        'Long namespaces are shortened. '
        'The complete names and dependency types appear in [focus-audit.json](focus-audit.json).','']
    def order(pair):
        n=pair[0]
        return (0 if n.endswith('.fc_sentence') else 1 if n.endswith('.fc_basis') else 2,n)
    for n,b in sorted(a['bodies'],key=order):
        m,k,t=entries[n]
        out+=['## '+n.split('.')[-1], '', '`'+m+'` · '+k, '', '```lean',short(t),short(b),'```','']
    logical = {n for n in a['basis'] if not n.startswith('Concise.')}
    require(logical == set('And Eq Exists False Iff Not Or And.intro Eq.refl Exists.intro Iff.intro Or.inl Or.inr'.split()),
        'logic in the input test')
    require({n for n,b in a['bodies']}==set(a['basis'])-logical,'input scope')
    require(set(a['plain'])==logical|{NS+'fc_plain'},'plain incidence language')
    require({n.split('.')[-1] for n,b in a['bodies']}==set((
        'AddPoint Corner Grid Origin Plus Radial Same SameRow ProbeHit Aligned Chain LineMotion '
        'fc_axis fc_basis fc_column fc_directions fc_double fc_link fc_points fc_rotation '
        'fc_sentence fc_shift fc_trace fc_walk rs_edge sc_pair sx_next sx_quiet').split())
        and len(a['bodies'])==28,'incidence definitions')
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
    log=(ROOT/'focus-replay.log').read_text().splitlines()
    d=json.loads((ROOT/'focus-audit.json').read_bytes())
    require(d['modules']==MODULES and src==(ROOT/'focus-input.txt').read_text() and sha(src.encode())==d['input_sha256']
        and d['parent_sha256']==DIGEST and log[0]=='Combined input '+d['input_sha256'],'combined source')
    require([m+'.lean' for m in MODULES] == sorted((p.name for p in ROOT.glob('ReturnFocus*.lean')),
            key=lambda n: MODULES.index(n[:-5])), 'module coverage')
    require({r['name']:[r['module'],r['kind']] for r in d['rows']}==roots and
        all(not r['axioms'] and r['type'] for r in d['rows']) and
        d['theorems']==sum(r['is_theorem'] for r in d['rows']) and
        len(d['rows'])==len(roots)==d['theorems']+19==112,'root declarations')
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
        and {n for n,b in d['bodies']}<=set(d['basis']) and NS+'fc_sentence' in d['basis'] and
        set(roots)-set(d['direct'])=={NS+n for n in MODEL_ROOTS},'coverage of abstract results')
    require(NS+'fc_solution' in d['direct'] and
        set(roots).intersection(d['basis'])=={NS+n for n in (
            'fc_sentence fc_basis fc_shift fc_axis fc_directions fc_points fc_double fc_walk '
            'fc_rotation fc_column fc_link fc_trace').split()},'incidence input')
    from point_formula import render
    raw=(ROOT/'point-sentence.json').read_bytes()
    literal,stats=render(json.loads(raw))
    require(literal==(ROOT/'ReturnFocusPlain.lean').read_text() and sha(raw)==d['formula_sha256']
        and d['formula']==stats and stats['nodes']==32602 and stats['quantifier_rank']==26,'point sentence')
    # Test whether the proofs used their proposed consequences.
    for name,expected in [('readings',{'fc_link_unique','fc_trace_unique','fc_trace','ge_touch'}),
                          ('weak',{'fc_distinct','fc_names','fc_quiet','fc_sym','ge_contact_active'}),
                          ('chain',{'fc_abelian','fc_centre','fc_phase','fc_commute','rs_norm_unit','fc_block'}),
                          ('operators',{'fc_point_pair','fc_loop_iff','ct_cycle','fc_chart_pair','fc_chart_exact'})]:
        reach=set(d[name])
        require({NS+n for n in expected} <= reach <= set(d['direct']),name+' subproof')
        forbidden=set('ex_real ex_gap ex_example ro_gap ro_example mi_example mi_gap ct_real ct_gap ct_example rs_real rs_gap rs_example rs_solution rs_balance fc_sentence rs_marked fc_iff fc_marked fc_basis fc_solution fc_example fc_gap fc_real'.split())
        if name in ('readings','weak','chain','operators'):
            require(not any(n.endswith('.Temperature.Response') for n in reach),'thermal response in '+name)
        if name in ('readings','weak'):
            forbidden.update('ordered_products mi_two ex_thermal ex_heat ex_solution ex_sync ct_solution ct_balance ct_marked'.split())
            forbidden.update('ReturnsAt Start Spine mi_grow ex_once ex_twice ro_law sc_cycle ir_datum'.split())
        if name=='chain':
            forbidden.update('Start ReturnsAt ex_thermal rs_abelian sc_cycle'.split())
        if name in ('chain','operators'):
            forbidden.update('fc_sentence ct_marked ct_balance ct_solution ex_common ex_sync ex_force ex_law mi_grow ro_law mi_two'.split())
        require(not {n.split('.')[-1] for n in reach} & forbidden,name+' higher-level dependency')
    require({NS+n for n in 'fc_plain fc_literal fc_iff fc_balance fc_solution fc_feedback fc_fold fc_equivalence fc_complete_table fc_datum fc_point_pair fc_point_heat fc_shift_of fc_marked'.split()} <= set(d['direct']), 'full recovery')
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
    for f,s in [('focus-inventory.md',inventory(d)),('focus-inputs.md',basis(d,entries)),('focus-history.json',history(d))]:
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
    path=ROOT/'ReturnFocus.zip'
    prefix='work-intrinsic-return-focus/'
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

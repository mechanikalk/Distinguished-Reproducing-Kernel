"""Offline audit and optional packaging. A new kernel check is replay_norm.py."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
import zipfile
import textwrap
from replay_norm import ROOT, PREV, DIGEST, NS, MODULES, MODEL_ROOTS, sha, assemble, require

SUPPLEMENT = ['legacy/'+n for n in ('Record.lean README.md check_legacy.py legacy-audit.json '
    'legacy-input.txt legacy-replay.log replay_legacy.py').split()]
FILES = ([m+'.lean' for m in MODULES] + SUPPLEMENT +
    'ReturnGeo.zip README.md replay_norm.py check_norm.py lean.sh lean_path.txt forbidden.txt '
    'norm-input.txt norm-replay.log norm-audit.json norm-inventory.md norm-inputs.md norm-history.json'.split())

def history(a):
    with zipfile.ZipFile(ROOT/'ReturnGeo.zip') as z:
        prev=json.loads(z.read(PREV+'geo-history.json'))
    require(json.loads((ROOT/'legacy/legacy-audit.json').read_bytes())['newly_proved']==[],
            'historical credit')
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
        'The statements use the notation of the source modules. The proof links give the source lines. '
        'Every entry has an empty axiom list. The full dependency signatures, including imported '
        'declarations, are in [norm-audit.json](norm-audit.json).', '']
    for m in MODULES:
        lines=(ROOT/(m+'.lean')).read_text().splitlines()
        out += ['## '+m,'']
        for row in a['rows']:
            if row['module'] != m:
                continue
            ident=row['name'].removeprefix(NS)
            i=next(i for i,l in enumerate(lines,1) if re.match(r'^(?:theorem|def) '+ident+r'\b',l))
            signature=re.split(r' :=(?: by)?\n', '\n'.join(lines[i-1:]), maxsplit=1)[0]
            if row['kind']=='definition':
                signature='\n'.join(lines[i-1:]).split('\n\n',1)[0]
            out+=['### ['+ident+']('+m+'.lean#L'+str(i)+')', '', row['kind'].capitalize(),
                '', '```lean', signature, '```','']
    return '\n'.join(out)

def basis(a, entries):
    out=['# The binary tests expanded','',
        'Lean follows both types and values from `nr_axis_datum`. The resulting '+str(len(a['basis']))+
        ' declarations include core logic. Below are all '+str(len(a['bodies']))+
        ' definitions and two structures with their constructor signatures. '+
        'The other 14 declarations are core logic. Long namespaces are shortened for display. '
        'The complete names and dependency types appear in [norm-audit.json](norm-audit.json).','']
    def order(pair):
        n=pair[0]
        return (0 if n.endswith('.nr_axis_datum') else 1 if n.endswith('.nr_axis_test') else 2,n)
    for n,b in sorted(a['bodies'],key=order):
        m,k,t=entries[n]
        out+=['## '+n.split('.')[-1], '', '`'+m+'` · '+k, '', '```lean',short(t),short(b),'```','']
    ctor=[n for n in a['basis'] if n.endswith('.mk')]
    logical = {n for n in a['basis'] if not n.startswith('Concise.')}
    require(logical == set('And Eq Exists False Iff Ne Not Or And.intro Eq.refl Exists.intro Iff.intro Or.inl Or.inr'.split()),
        'logic in the input test')
    require({n.split('.')[-2] for n in ctor}=={'Parallel','Bridge'},
        'structure signatures')
    require(len(ctor)==2 and len(a['bodies'])==14 and len(a['basis'])==32, 'input scope')
    require({n.split(".")[-1] for n,b in a['bodies']} == set(
        'Origin Radial Same SameRow Aligned LineMotion sc_pair sx_next sx_quiet '
        'ge_walk nr_axis_test ge_shift nr_axis_cross nr_axis_datum'.split()), 'unexpected input definitions')
    for n in ctor:
        m,k,t=entries[n]
        out+=['## '+n.split('.')[-2], '', '`'+m+'` · constructor signature', '', '```lean',short(t),'```','']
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
    log=(ROOT/'norm-replay.log').read_text().splitlines()
    d=json.loads((ROOT/'norm-audit.json').read_bytes())
    require(d['modules']==MODULES and src==(ROOT/'norm-input.txt').read_text() and sha(src.encode())==d['input_sha256']
        and d['parent_sha256']==DIGEST and log[0]=='Combined input '+d['input_sha256'],'combined source')
    require([m+'.lean' for m in MODULES] == sorted((p.name for p in ROOT.glob('ReturnNorm*.lean')),
            key=lambda n: MODULES.index(n[:-5])), 'module coverage')
    require({r['name']:[r['module'],r['kind']] for r in d['rows']}==roots and
        all(not r['axioms'] and r['type'] for r in d['rows']) and
        d['theorems']==sum(r['is_theorem'] for r in d['rows']) and
        len(d['rows'])==len(roots)==d['theorems']+7==71,'root declarations')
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
        and {n for n,b in d['bodies']}<=set(d['basis']) and NS+'nr_axis_datum' in d['basis'] and
        set(roots)-set(d['direct'])=={NS+n for n in MODEL_ROOTS},'coverage of abstract results')
    require(NS+'nr_binary' in d['direct'] and set(roots).intersection(d['basis'])=={NS+n for n in 'nr_axis_datum nr_axis_test nr_axis_cross'.split()},
        'binary input and local definitions')
    # Fixed rows and propagation from the chosen motions precede reconstruction. They may use a
    # transfer lemma on parallel rows, without invoking a chart or model.
    for name,expected in [('isolated',{'nr_axis_basic','nr_axis_fixed'}),
                          ('geometric',{'nr_axis_turn','nr_axis_recover'})]:
        reach=set(d[name])
        require({NS+n for n in expected} <= reach <= set(d['direct']),name+' subproof')
        forbidden=set('ir_solve rb_previous rb_at_origin rb_solve rb_no_loop rb_clean ir_base '
                      'sc_cycle sc_repeat Dual Spine ReturnsAt dc_chart dc_rebuild Temperature '
                      'dc_response ordered_products rb_actions rb_joint rr_previous rr_growth rr_actions'.split())
        require(not {n.split('.')[-1] for n in reach} & forbidden, name+' reconstruction used')
        require({n for n in reach if entries[n][0].startswith('DualChart')} <= {NS+'dc_parallel_row'},
                name+' imported chart dependency')
        require(all(not entries[n][0].startswith(('Energy','Temperature','FieldModel','ClaudeModel','thermal.'))
                    for n in reach), name+' model or temperature used')
    # The local-to-global implication should never consume the desired selection result.
    thermal=set(d['thermal'])
    expected={'nr_expand','nr_global','nr_plane','nr_reversal_unit','nr_thermal','nr_gap','nr_quotient'}
    require({NS+n for n in expected} <= thermal <= set(d['direct']), 'thermal derivation')
    forbidden={'positive_joint','sc_cycle','sc_base','nr_axis_datum','nr_joint','nr_joint_solution',
               'nr_unmarked','cl_datum','cl_full','ir_base','ir_table','ge_actions','rr_actions',
               'rb_actions','script_sign_history','ordered_cycle','nr_example'}
    require(not {n.split('.')[-1] for n in thermal} & forbidden,'prior selection used for thermal result')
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
    for f,s in [('norm-inventory.md',inventory(d)),('norm-inputs.md',basis(d,entries)),('norm-history.json',history(d))]:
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
    path=ROOT/'ReturnNorm.zip'
    prefix='work-intrinsic-return-normalization/'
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

"""Offline audit and optional packaging. A new kernel check is replay_mid.py."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
import zipfile
import textwrap
from replay_mid import ROOT, PREV, DIGEST, NS, MODULES, MODEL_ROOTS, sha, assemble, require

SUPPLEMENT = ['legacy/'+n for n in ('Collapse.lean README.md check_legacy.py legacy-audit.json '
    'legacy-input.txt legacy-replay.log replay_legacy.py').split()]
SUPPLEMENT += ['types/'+n for n in 'README.md Repairs.lean Bridge.lean replay.py types-audit.json'.split()]
FILES = ([m+'.lean' for m in MODULES] + SUPPLEMENT +
    'ReturnOrbit.zip README.md replay_mid.py check_mid.py lean.sh lean_path.txt forbidden.txt '
    'mid-input.txt mid-replay.log mid-audit.json mid-inventory.md mid-inputs.md mid-history.json'.split())

def history(a):
    with zipfile.ZipFile(ROOT/'ReturnOrbit.zip') as z:
        prev=json.loads(z.read(PREV+'orbit-history.json'))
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
        'The statements use the notation of the source modules. The proof links give the source lines. '
        'Every entry has an empty axiom list. The full dependency signatures, including imported '
        'declarations, are in [mid-audit.json](mid-audit.json).', '']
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
    out=['# Equivalence classes of symmetric tables','',
        'Lean follows both types and values from `mi_two`. The resulting '+str(len(a['basis']))+
        ' declarations include core logic. Here are the '+str(len(a['bodies']))+
        ' project definitions and the full Bridge constructor. The only external argument is the binary relation. '
        'Long namespaces are shortened. '
        'The complete names and dependency types appear in [mid-audit.json](mid-audit.json).','']
    def order(pair):
        n=pair[0]
        return (0 if n.endswith('.mi_two') else 1 if n.endswith('.mi_same') else 2,n)
    for n,b in sorted(a['bodies'],key=order):
        m,k,t=entries[n]
        out+=['## '+n.split('.')[-1], '', '`'+m+'` · '+k, '', '```lean',short(t),short(b),'```','']
    logical = {n for n in a['basis'] if not n.startswith('Concise.')}
    require(logical == set('And Eq Exists False Iff Not Or And.intro Eq.refl Exists.intro Iff.intro Or.inl Or.inr'.split()),
        'logic in the input test')
    names = {NS+'mi_same', NS+'mi_two', NS+'sc_pair', NS.removesuffix('Joint.')+'LineMotion',
        'Concise.NativeIncidencePlane.Radial','Concise.NativeIncidenceDiagram.LocalBook.SameRow',
        'Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Aligned'}
    profile='Concise.NativeIncidenceDiagram.LocalBook.Profile.'
    names.update({profile+'Reverse',profile+'Generation.ProbeHit'})
    other={profile+'Bridge',profile+'Bridge.mk'}
    require({n for n,b in a['bodies']}==names and set(a['basis'])==names|logical|other, 'input scope')
    for n in sorted(other):
        m,k,t=entries[n]
        out+=['## '+n.removeprefix(profile), '', '`'+m+'` · '+k, '', '```lean',short(t),'```','']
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
    log=(ROOT/'mid-replay.log').read_text().splitlines()
    d=json.loads((ROOT/'mid-audit.json').read_bytes())
    require(d['modules']==MODULES and src==(ROOT/'mid-input.txt').read_text() and sha(src.encode())==d['input_sha256']
        and d['parent_sha256']==DIGEST and log[0]=='Combined input '+d['input_sha256'],'combined source')
    require([m+'.lean' for m in MODULES] == sorted((p.name for p in ROOT.glob('ReturnMid*.lean')),
            key=lambda n: MODULES.index(n[:-5])), 'module coverage')
    require({r['name']:[r['module'],r['kind']] for r in d['rows']}==roots and
        all(not r['axioms'] and r['type'] for r in d['rows']) and
        d['theorems']==sum(r['is_theorem'] for r in d['rows']) and
        len(d['rows'])==len(roots)==d['theorems']+13==128,'root declarations')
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
        and {n for n,b in d['bodies']}<=set(d['basis']) and NS+'mi_two' in d['basis'] and
        set(roots)-set(d['direct'])=={NS+n for n in MODEL_ROOTS},'coverage of abstract results')
    require(NS+'mi_exact' in d['direct'] and
        set(roots).intersection(d['basis'])=={NS+'mi_two', NS+'mi_same'},'incidence input')
    # Test whether the proofs used their proposed consequences.
    for name,expected in [('readings',{'mi_surj_onto','mi_surj_points'}),
                          ('weak',{'mi_shared','mi_pairs','mi_turns'}),
                          ('chain',{'mi_classify','mi_plus','mi_minus'}),
                          ('operators',{'mi_operators','mi_growth_split','mi_quarter_iff','mi_pure','mi_words','mi_ratio'})]:
        reach=set(d[name])
        require({NS+n for n in expected} <= reach <= set(d['direct']),name+' subproof')
        forbidden=set('nx_return nx_stage ro_tables ro_example ro_gap ro_run ro_exact ro_fold mi_example mi_gap mi_exact mi_recovery cl_datum sc_datum'.split())
        if name=='readings':
            forbidden.update('ro_law cl_full mi_two mi_grow ordered_products sy_table'.split())
        if name=='weak':
            forbidden.update('cl_full mi_two sy_table ordered_products nx_joint cl_larger nx_full'.split())
        if name=='chain':
            forbidden.update('mi_grow ro_law mi_cycle ordered_products'.split())
        if name=='operators':
            require(not any(n.endswith('.Temperature.Response') for n in reach),'thermal response in operators')
            forbidden.update('mi_two ro_law mi_cycle mi_classify ordered_thermal_iff positive_selection'.split())
        require(not {n.split('.')[-1] for n in reach} & forbidden,name+' higher-level dependency')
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
    for f,s in [('mid-inventory.md',inventory(d)),('mid-inputs.md',basis(d,entries)),('mid-history.json',history(d))]:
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
    path=ROOT/'ReturnMid.zip'
    prefix='work-intrinsic-return-intermediate/'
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

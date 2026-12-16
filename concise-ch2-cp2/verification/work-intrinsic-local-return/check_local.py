"""Offline audit and optional packaging. A new kernel check is replay_local.py."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
import zipfile
import textwrap
from replay_local import ROOT, PREV, DIGEST, NS, MODULES, sha, assemble, require

EXTRAS = (['helpers/'+n for n in (
    'Helpers.lean README.md check_helpers.py replay_helpers.py helpers-audit.json helpers-history.json '
    'helpers-index.md helpers-external.md helpers-input.txt helpers-replay.log').split()]
    + ['search/'+n for n in (
    'README.md Search.txt check_search.py replay_search.py search-audit.json search-input.txt search-replay.log').split()])
FILES = ([m+'.lean' for m in MODULES] + EXTRAS +
    'MotionFrame.zip README.md replay_local.py check_local.py lean.sh lean_path.txt forbidden.txt '
    'local-input.txt local-replay.log local-audit.json local-inventory.md local-basis.md local-history.json'.split())

def history(a):
    with zipfile.ZipFile(ROOT/'MotionFrame.zip') as z:
        prev=json.loads(z.read(PREV+'frame-history.json'))
    groups=prev['classes']
    h=json.loads((ROOT/'helpers/helpers-history.json').read_bytes())
    original,remaining=set(h['original']),set(h['remaining'])
    require(not original & remaining and
        {n for n,k in groups.items() if k=='open_filtered'}==original|remaining,'historical helpers')
    for n in original:
        groups[n]='helper_replaced'
    counts=Counter(groups.values())
    require(len(groups)==7343 and counts==Counter(primary=4269,energy=36,legacy=320,
        replaced=35,helper_replaced=112,open_types=2416,open_filtered=153,open_search=2),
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
        'declarations, are in [local-audit.json](local-audit.json).', '']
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
    out=['# The table tests expanded','',
        'Lean follows both types and values from `lg_input`. The resulting '+str(len(a['basis']))+
        ' declarations include core logic. Below are all '+str(len(a['bodies']))+
        ' definitions and the four structure constructors that give the remaining premises. '+
        'The other 14 declarations are core logic. Long namespaces are shortened for display. '
        'The complete names and dependency types appear in [local-audit.json](local-audit.json).','']
    def order(pair):
        n=pair[0]
        return (0 if n.endswith('.lg_input') else 1 if n.endswith('.lg_repeat') else 2,n)
    for n,b in sorted(a['bodies'],key=order):
        m,k,t=entries[n]
        out+=['## '+n.split('.')[-1], '', '`'+m+'` · '+k, '', '```lean',short(t),short(b),'```','']
    ctor=[n for n in a['basis'] if n.endswith('.mk')]
    require(len(ctor)==4 and len(a['bodies'])==54 and len(a['basis'])==76, 'input scope')
    for n in ctor:
        m,k,t=entries[n]
        out+=['## '+n.split('.')[-2], '', '`'+m+'` · constructor signature', '', '```lean',short(t),'```','']
    return '\n'.join(out)

def check(write):
    src,roots=assemble()
    log=(ROOT/'local-replay.log').read_text().splitlines()
    d=json.loads((ROOT/'local-audit.json').read_bytes())
    require(d['modules']==MODULES and src==(ROOT/'local-input.txt').read_text() and sha(src.encode())==d['input_sha256']
        and d['parent_sha256']==DIGEST and log[0]=='Combined input '+d['input_sha256'],'combined source')
    require([m+'.lean' for m in MODULES] == sorted((p.name for p in ROOT.glob('Local*.lean')),
            key=lambda n: MODULES.index(n[:-5])), 'module coverage')
    require({r['name']:[r['module'],r['kind']] for r in d['rows']}==roots and
        all(not r['axioms'] and r['type'] for r in d['rows']) and
        d['theorems']==sum(r['is_theorem'] for r in d['rows']) and
        len(d['rows'])==len(roots)==d['theorems']+7,'root declarations')
    require(all("'"+n+"' does not depend on any axioms" in log for n in roots),'printed axiom lists')
    entries={n:(m,k,s) for n,m,k,s in d['entries']}
    owners=set(d['owners'])
    counts=Counter(k for m,k,t in entries.values())
    require(len(entries)==len(d['entries'])==d['declarations'] and set(m for m,k,t in entries.values())==owners
        and d['proofs']==counts['theorem'] and not (set(counts)-{'theorem','definition','opaque','constructor','inductive','recursor'})
        and all(s.strip() for m,k,s in entries.values()),'submitted entries')
    require(set(roots) <= entries.keys() and set(d['basis'])<=set(d['direct'])<=entries.keys()
        and {n for n,b in d['bodies']}<=set(d['basis']) and NS+'lg_input' in d['basis'] and
        set(roots)-set(d['direct'])=={NS+'lg_exists',NS+'lg_gap',NS+'lg_witness'},'coverage of abstract results')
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
    for supplement in ['helpers','search']:
        subprocess.run([sys.executable,'-B',f'{supplement}/check_{supplement}.py'],cwd=ROOT,check=True)
    for f,s in [('local-inventory.md',inventory(d)),('local-basis.md',basis(d,entries)),('local-history.json',history(d))]:
        if write:
            (ROOT/f).write_text(s)
        require((ROOT/f).read_text()==s,f)
    manifest=''.join(sha((ROOT/f).read_bytes())+'  '+f+'\n' for f in sorted(FILES))
    if write:
        (ROOT/'SHA256SUMS').write_text(manifest)
    require(manifest==(ROOT/'SHA256SUMS').read_text(),'file hashes')
    print(f"Checked {len(roots)} roots and {len(entries)} submitted declarations including {d['proofs']} proofs.")
    print('Reconciled 7,343 historical names. Verified archive inputs and checksums.')

def pack():
    path=ROOT/'LocalReturn.zip'
    prefix='work-intrinsic-local-return/'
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

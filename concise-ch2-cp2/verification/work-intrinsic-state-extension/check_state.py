"""Offline audit and optional packaging. A new kernel check is replay_state.py."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys
import zipfile
import textwrap
from replay_state import ROOT, PREV, DIGEST, NS, MODULES, MODEL_ROOTS, sha, assemble, require

SUPPLEMENTS = {
    'helpers': 'Logic.lean README.md check_helpers.py consumers-input.txt consumers.json consumers.log '
        'helpers-audit.json helpers-index.md helpers-input.txt helpers-replay.log replay_helpers.py',
    'quotient': 'Bottom.lean Boundary.lean README.md archive.py boundary-audit.json boundary-input.txt '
        'check_quotient.py quotient-audit.json quotient-external.md quotient-input.txt quotient-paths.json.gz '
        'quotient-replay.log replay_boundary.py replay_quotient.py survey.py',
}
EXTRAS = [directory+'/'+name for directory,files in SUPPLEMENTS.items() for name in files.split()]
FILES = ([m+'.lean' for m in MODULES] + EXTRAS +
    'GrowthClosure.zip README.md replay_state.py check_state.py lean.sh lean_path.txt forbidden.txt '
    'state-input.txt state-replay.log state-audit.json state-inventory.md state-basis.md state-history.json'.split())

def history(a):
    with zipfile.ZipFile(ROOT/'GrowthClosure.zip') as z:
        prev=json.loads(z.read(PREV+'closure-history.json'))
    groups=prev['classes']
    for directory,size in [('helpers',0),('quotient',1)]:
        h=json.loads((ROOT/directory/(directory+'-audit.json')).read_bytes())
        added=set(h['newly_proved'])
        require(len(added)==size and all(groups[n]=='open_types' for n in added) and
            added <= {row['name'] for row in h['rows'] if row['is_theorem']} and
            added <= {entry[0] for entry in h['entries'] if entry[2]=='theorem'} and
            added <= set(h['reproduced']), 'restored proofs for '+directory)
        for n in added:
            groups[n]=directory+'_recovered'
    counts=Counter(groups.values())
    require(len(groups)==7343 and counts==Counter(primary=4269,energy=36,legacy=320,
        replaced=35,helper_replaced=112,type_repaired=33,open_repaired=9,trace_recovered=18,accept_recovered=21,open_types=2334,quotient_recovered=1,open_filtered=153,open_search=2),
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
        'declarations, are in [state-audit.json](state-audit.json).', '']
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
        'Lean follows both types and values from `st_input`. The resulting '+str(len(a['basis']))+
        ' declarations include core logic. Below are all '+str(len(a['bodies']))+
        ' definitions and the signatures of five structures, each with one constructor. '+
        'The other 14 declarations are core logic. Long namespaces are shortened for display. '
        'The complete names and dependency types appear in [state-audit.json](state-audit.json).','']
    def order(pair):
        n=pair[0]
        return (0 if n.endswith('.st_input') else 1 if n.endswith('.st_test') else 2,n)
    for n,b in sorted(a['bodies'],key=order):
        m,k,t=entries[n]
        out+=['## '+n.split('.')[-1], '', '`'+m+'` · '+k, '', '```lean',short(t),short(b),'```','']
    ctor=[n for n in a['basis'] if n.endswith('.mk')]
    require(len(ctor)==5 and len(a['bodies'])==52 and len(a['basis'])==76, 'input scope')
    for n in ctor:
        m,k,t=entries[n]
        out+=['## '+n.split('.')[-2], '', '`'+m+'` · constructor signature', '', '```lean',short(t),'```','']
    return '\n'.join(out)

def check(write):
    src,roots=assemble()
    log=(ROOT/'state-replay.log').read_text().splitlines()
    d=json.loads((ROOT/'state-audit.json').read_bytes())
    require(d['modules']==MODULES and src==(ROOT/'state-input.txt').read_text() and sha(src.encode())==d['input_sha256']
        and d['parent_sha256']==DIGEST and log[0]=='Combined input '+d['input_sha256'],'combined source')
    require([m+'.lean' for m in MODULES] == sorted((p.name for p in ROOT.glob('State*.lean')),
            key=lambda n: MODULES.index(n[:-5])), 'module coverage')
    require({r['name']:[r['module'],r['kind']] for r in d['rows']}==roots and
        all(not r['axioms'] and r['type'] for r in d['rows']) and
        d['theorems']==sum(r['is_theorem'] for r in d['rows']) and
        len(d['rows'])==len(roots)==d['theorems']+10,'root declarations')
    require(all("'"+n+"' does not depend on any axioms" in log for n in roots),'printed axiom lists')
    entries={n:(m,k,s) for n,m,k,s in d['entries']}
    owners=set(d['owners'])
    counts=Counter(k for m,k,t in entries.values())
    require(len(entries)==len(d['entries'])==d['declarations'] and set(m for m,k,t in entries.values())==owners
        and d['proofs']==counts['theorem'] and not (set(counts)-{'theorem','definition','opaque','constructor','inductive','recursor'})
        and all(s.strip() for m,k,s in entries.values()),'submitted entries')
    require(set(roots) <= entries.keys() and set(d['basis'])<=set(d['direct'])<=entries.keys()
        and {n for n,b in d['bodies']}<=set(d['basis']) and NS+'st_input' in d['basis'] and
        set(roots)-set(d['direct'])=={NS+n for n in MODEL_ROOTS},'coverage of abstract results')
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
    for supplement in SUPPLEMENTS:
        subprocess.run([sys.executable,'-B',f'{supplement}/check_{supplement}.py'],cwd=ROOT,check=True)
    for f,s in [('state-inventory.md',inventory(d)),('state-basis.md',basis(d,entries)),('state-history.json',history(d))]:
        if write:
            (ROOT/f).write_text(s)
        require((ROOT/f).read_text()==s,f)
    manifest=''.join(sha((ROOT/f).read_bytes())+'  '+f+'\n' for f in sorted(FILES))
    if write:
        (ROOT/'SHA256SUMS').write_text(manifest)
    require(manifest==(ROOT/'SHA256SUMS').read_text(),'file hashes')
    print(f"Checked {len(roots)} roots and {len(entries)} submitted declarations including {d['proofs']} proofs.")
    print('Historical proofs with exact statements recovered or retained: 4,845 of 7,343. Remaining: 2,498.')

def pack():
    path=ROOT/'StateExtension.zip'
    prefix='work-intrinsic-state-extension/'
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

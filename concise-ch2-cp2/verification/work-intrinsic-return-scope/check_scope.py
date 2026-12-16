"""Verify the saved audit, exact dependencies and local proposition inventory."""
import argparse
import gzip
import json
from collections import Counter
import zipfile
from replay_scope import ROOT, NS, MODS, SCOPES, MODELS, assemble, require, sha

def check():
    src,roots=assemble()
    require(src==(ROOT/'scope-input.txt').read_text(),'Stale combined source')
    log=(ROOT/'scope-replay.log').read_text().splitlines()
    data=json.loads(gzip.decompress((ROOT/'scope-audit.json.gz').read_bytes()))
    require(sha(src.encode())==data['input_sha256'] and log[0]=='Combined input '+data['input_sha256'],'Replay hash')
    require(data['trust']==data['imports']==0,'Kernel configuration')
    require('Corrupted proof rejected' in log,'Negative control')
    entries={n:(m,k,s,deps) for n,m,k,s,deps in data['entries']}
    require(len(entries)==len(data['entries'])==data['declarations'],'Declaration count')
    require(sum(1 for m,k,s,d in entries.values() if k=='theorem')==data['proofs'],'Proof count')
    require(len(entries)+len(data['generated'])==data['checked'],'Generated count')
    require(not set(entries).intersection(data['generated']),'Generated recursors')
    require(data['new_modules']==MODS and set(data['owners'])=={m for m,k,s,d in entries.values()},'Owners')
    require(not set(data['excluded']).intersection(data['owners']),'Excluded modules')
    for n,(m,k,s,ds) in entries.items():
        require(k not in ('axiom','quotient') and not (m.startswith(('Mathlib','Drk','Energy')) or
            n in ('sorryAx','Classical.choice','Quot.sound','propext')),'Forbidden declaration '+n)
        require(all(x in entries for x in ds),'Open dependency '+n)
    local={n:v for n,v in roots.items() if n.startswith('scp_')}
    require(len(local)==8 and sum(1 for m,k in local.values() if k=='theorem')==8,'Local count')
    require(len(data['rows'])==204 and data['theorems']==191,'Combined count')
    for r in data['rows']:
        n=r['name']
        require(not r['axioms'] and entries[n][:3]==(r['module'],r['kind'],r['type']),'Root '+n)
        require("'"+n+"' does not depend on any axioms" in log,'Axiom log '+n)
    require({r['name'].removeprefix(NS):[r['module'],r['kind']] for r in data['rows']
          if r['module'] in MODS}==roots,'Local inventory')
    def closure(names):
        pending=list(names)
        seen=set()
        while pending:
            n=pending.pop()
            if n in seen:
                continue
            seen.add(n)
            pending.extend(entries[n][3])
        return seen
    for group,lst in SCOPES.items():
        require(closure([NS+n for n in lst.split()])==set(data[group]),'Scope '+group)
    direct=closure([r['name'] for r in data['rows'] if r['name'].removeprefix(NS) not in MODELS])
    require(direct==set(data['direct']),'Abstract closure')
    require(not any('Concise.FieldModel.' in n or 'Concise.ClaudeModel.' in n for n in direct),'Concrete dependency')
    for group in ('datum','origin','gain'):
        hit={n.split('.')[-1] for n in data[group]}
        require(not hit.intersection({'co_process','co_datum','mt_equivalent','co_tower','mt_tower'}),
          'Circular dependency in '+group)
    structural = {'Nat','Bool',NS+'co_process',NS+'co_origin',NS+'mt_datum',NS+'er_fresh',NS+'mt_process'}
    for root in ['mt_intersection','mt_gain']:
        reached = closure([NS+root])
        require(not (structural & reached),'Upstream test in '+root)
        require({NS+'mt_origin',NS+'mt_nine',NS+'mt_positive',NS+'mt_transport'}<=reached,'Missing cases')
    require(not {'Nat','Bool'}.intersection(data['reduced']),'Number or boolean entered reduction')
    require(not any(m.startswith('Mathlib') for m in data['source_imports']),'Mathlib imported')
    require(set(data['excluded'])==set((ROOT/'forbidden.txt').read_text().splitlines()),'Module exclusion inventory')
    require(all(entries[n][1]!='theorem' for n in data['datum']),'Input contains a theorem')
    require(not {'Nat','Bool',NS+'er_fresh',NS+'co_process'}.intersection(data['datum']),'Input primitives')
    for kind in ('verified-bit','first-step and all radial fixed-state','finite-depth'):
        require(any(l.startswith("Verified "+str(data['proofs'])+' '+kind+' memberships') for l in log),kind)
    old=json.loads((ROOT/'prior/coherence-history.json').read_text())
    counts=Counter(old['classes'].values())
    remain=sum(v for k,v in counts.items() if k.startswith('open_'))
    require(dict(counts)==old['counts'] and sum(counts.values())==7343 and remain==2435,'Historical inventory')
    require(not {'Nat','Bool', NS+'mt_tower',NS+'mt_equivalent',NS+'co_process',NS+'rf_solution'} & set(data['effects']),'Motion argument uses an unnecessary downstream result')
    require(NS+'mt_tower' in data['same_motion'] and NS+'mt_tower' not in data['history'],'Tower use')
    require(all(not n.startswith(('Concise.FieldModel.','Concise.ClaudeModel.')) for n in data['tower']),'Model in recovery')
    require(len(data['tower'])==7040 and sum(entries[n][1]=='theorem' for n in data['tower'])==5464,'Main recovery graph changed')
    require(NS+'mt_missing' in closure([NS+'scp_inhabited']),'Model witness absent')
    for key,root,count in [('response_rule','rf_solution',52),('witness','scp_inhabited',9972)]:
        reached=closure([NS+root])
        require(len(reached)==count,'Unexpected closure '+root)
        data[key]=sorted(reached)
    targets={'Dual','Cube','Start','IntrinsicChart','WholeComparison','Nat','Bool','Response'}
    for key in ('response_rule','datum'):
        require(not targets.intersection(n.split('.')[-1] for n in data[key]),'Recovered formula or target in '+key)
        require(all(entries[n][1]!='theorem' for n in data[key]),'Theorem in '+key)
    require(NS+'mt_datum' not in data['response_rule'] and NS+'rf_solution' not in data['datum'],'Recursive input')
    require({'Dual','Cube'}.issubset(n.split('.')[-1] for n in data['solution']),'Cubic target missing')
    return entries,data,local

def reports(entries,data,local):
    lines=['# What the datum and recording rules entail', '',
           'The [entry point](prior/meet-input.txt#L4563) is a predicate on binary relations. All the local statements below have empty axiom lists. The displayed signatures retain all mathematical premises.', '']
    prior=''
    for n,(m,k) in local.items():
        if m!=prior:
            lines.extend(['## '+m,''])
            prior=m
        source=(ROOT/(m+'.lean')).read_text()
        index=source.index(('theorem ' if k=='theorem' else 'def ')+n+' ')
        label='### ['+n+']('+m+'.lean#L'+str(1+source[:index].count('\n'))+')'
        sig=entries[NS+n][2].replace(NS,'')
        lines.extend([label,'',k.capitalize(),'','~~~lean',sig,'~~~',''])
    scopes=['# Dependency scopes','',
        'Counts overlap. Each row is recomputed by following the direct dependencies of the indicated roots in the [saved graph](scope-audit.json.gz). The concrete example roots are excluded from the abstract closure.','',
        '| Roots | Declarations | Proofs |','|---|---:|---:|']
    for g,n in list(SCOPES.items())+[('direct','All abstract roots'),('response_rule','rf_solution alone'),('witness','scp_inhabited including its model')]:
        s=data[g]
        scopes.append(f'| {n} | {len(s):,} | {sum(entries[x][1]=="theorem" for x in s):,} |')
    scopes.extend(['','## What enters the solution rule','',
        'The 52 declarations used to express `rf_solution` are listed here. The checker also verifies that both input predicates exclude the cubic definitions, recovered chart, natural numbers, Booleans and temperature response.', '',
        '| Name | Module | Kind |','|---|---|---|'])
    for n in data['response_rule']:
        m,k,_,_=entries[n]
        scopes.append('| '+'.'.join(n.split('.')[-2:] if n.endswith('.mk') else n.split('.')[-1:])+' | '+m+' | '+k+' |')
    scopes.extend(['','## What enters the datum','',
          'The table lists every declaration needed to form the input proposition. Its terms contain no choice of scalar field, formula for the kernels or family list.','',
          '| Name | Module | Kind |','|---|---|---|'])
    for n in data['datum']:
        m,k,_,_=entries[n]
        scopes.append('| '+'.'.join(n.split('.')[-2:] if n.endswith('.mk') else n.split('.')[-1:])+' | '+m+' | '+k+' |')
    scopes.extend(['','## The two structures in the input',''])
    for n in data['datum']:
        if n.endswith('.mk'):
            scopes.extend(['### '+n.split('.')[-2],'','~~~lean',entries[n][2],'~~~',''])
    scopes.extend(['','## Project definitions used to form the datum and in the stationary case',''])
    for n,body in data['bodies']:
        if n in data['datum'] or n.removeprefix(NS) in local:
            scopes.extend(['### '+n.removeprefix(NS),'','~~~lean',body,'~~~',''])
    return {'scope-inventory.md':'\n'.join(lines), 'scope-scopes.md':'\n'.join(scopes)}

def verify_history(entries, data):
    """Compare the ledger with the live historical reports in the parent workspace."""
    base=json.loads((ROOT.parent/'work-intrinsic-joint-adjoints/joint-basis.json').read_bytes())
    classes=json.loads((ROOT/'prior/coherence-history.json').read_bytes())['classes']
    reports=base['reports']
    require(len(reports)==42 and reports[0]['path']=='concise-audit.json','Report sources')
    for r in reports:
        require(sha((ROOT.parent/r['path']).read_bytes())==r['sha256'],'Report changed '+r['path'])
    idx={n:v['report'] for n,v in base['entries'].items() if v['report'] is not None}
    require(idx.keys()==classes.keys(),'Historical names')
    original={n for n,k in idx.items() if k==0}
    outstanding={n for n,c in classes.items() if c.startswith('open_')}
    require(len(original)==3772 and outstanding<=original and len(original-outstanding)==1337,'Original report counts')
    overlap={n for n in data['tower'] if n in idx and entries[n][1]=='theorem'}
    print('Verified all 42 earlier report hashes. The original report accounts for 1,337 retained and 2,435 outstanding names.')
    print('Name overlap of mt_tower with the earlier inventory',len(overlap),'and with the original report',len(overlap & original))

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--save',action='store_true')
    ap.add_argument('--pack',action='store_true')
    ap.add_argument('--history',action='store_true',help='Compare the ledger with all 42 live predecessor reports')
    args=ap.parse_args()
    entries,data,local=check()
    if args.history:
        verify_history(entries,data)
    for name,text in reports(entries,data,local).items():
        if args.save:
            (ROOT/name).write_text(text)
        else:
            require(text==(ROOT/name).read_text(),name+' differs')
    files=sorted([m+'.lean' for m in MODS]+['README.md','scope-inventory.md','scope-scopes.md',
        'prior/meet-input.txt','prior/coherence-history.json',
        'check_scope.py','replay_scope.py','lean.sh','lean_path.txt','forbidden.txt',
        'scope-replay.log','scope-input.txt','scope-audit.json.gz'])
    sums=''.join(sha((ROOT/f).read_bytes())+'  '+f+'\n' for f in files)
    if args.save:
        (ROOT/'SHA256SUMS').write_text(sums)
    else:
        require((ROOT/'SHA256SUMS').read_text()==sums,'Manifest differs')
    if args.pack:
        archive=ROOT/'ReturnScope.zip'
        with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED) as z:
            for f in files+['SHA256SUMS']:
                z.write(ROOT/f,'work-intrinsic-return-scope/'+f)
        print('Archive SHA256',sha(archive.read_bytes()))
    print('Verified 8 local theorems and no new definitions in',len(MODS),'modules.')
    print('Checked',data['checked'],'kernel declarations including',data['proofs'],'proofs.')
    print('Historical ledger unchanged. 4,908 of 7,343 retained. 2,435 outstanding.')

if __name__=='__main__':
    main()

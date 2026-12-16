"""Read the prior searchable index and join the verified local declarations, without copying it."""
import argparse
from collections import Counter
from check import HERE, PREV, audit, load, names, pinned, require, sha

def build():
    pinned()
    ext = audit()
    base = load(PREV.parent/'work-intrinsic-phase-growth/Propositions.json')
    reports = base['reports']
    entries = base['entries']
    for report in reports:
        require(sha(HERE.parent/report['path'])==report['sha256'],report['path'])
    original=load(HERE.parent/reports[0]['path'])
    require(sha(HERE.parent.parent/original['signature_report'])==reports[0]['signatures'],'signatures')
    for src,digest in original['source_sha256'].items():
        require(sha(HERE.parent.parent/src)==digest,src)
    for report in reports[1:]:
        path=HERE.parent/report['path']
        folder=path.parent
        root=folder.parent if folder.name=='thermal' else folder
        local=load(folder/'checkpoint.json')['local_files']
        require(local[str(path.relative_to(root))]==report['sha256'],path)
        prior=load(path)
        for module in {r['module'] for r in prior['rows']}:
            src=module.replace('.','/')+'.lean'
            require(sha(root/src)==local[src],src)
    prior = load(PREV/'modulus-audit.json')
    require(all(row['axioms']==[] for row in prior['rows']),'modulus axioms')
    for row in prior['rows']:
        name = row['name']
        require(name not in entries,name)
        entries[name]=dict(signature=row['type'],axioms=row['axioms'],kind=row['kind'],
            module=row['module'],audit=len(reports))
    reports.append(dict(path=str(PREV.name+'/modulus-audit.json'),theorems=prior['theorems'],with_axioms=0,sha256=sha(PREV/'modulus-audit.json')))
    for row in ext['rows']:
        name = row['name']
        require(name not in entries,name)
        entries[name]=dict(signature=row['type'],axioms=row['axioms'],kind=row['kind'],
            module=row['module'],audit=len(reports))
    reports.append(dict(path=str(HERE.name+'/script-audit.json'),theorems=ext['theorems'],with_axioms=0))
    return reports,entries,ext

def guides(reports,entries,ext):
    sources = names()
    traces = {r['root']:r for r in ext['traces']}
    count = Counter(p[2] for p in sources.values())
    text = ['# New declarations','',
        f"{count['theorem']} named theorems and {count['def']} definitions. The checker also inventories "
        f"{ext['declarations']-len(sources)} generated declarations. Each size includes the declaration itself. "
        "The [audit](script-audit.json) gives the statements and their local dependencies.",'',
        '| Declaration | Kind | Dependency count |','| --- | --- | ---: |']
    for n,(mod,line,kind) in sources.items():
        text.append(f"| [{'.'.join(n.split('.')[-2:])}]({mod}.lean#L{line}) | {kind} | {traces[n]['size']:,} |")
    yield 'Declarations.md','\n'.join(text)+'\n'
    proofs = {n:d for n,d in entries.items() if d['kind']=='theorem'}
    groups = Counter(tuple(sorted(v['axioms'])) for v in proofs.values())
    terms,core = set(ext['terms']),set(ext['native_core'])
    mixed = set(ext['mixed_core'])
    with_axioms = {n for n,d in proofs.items() if d['axioms']}
    require(not terms & with_axioms,'axioms in indexed replay')
    require(sum(r['theorems'] for r in reports)==len(proofs),'count')
    lines = ['# Proposition inventory','',
        f"The [indexer](inventory.py) joins {len(reports)} saved reports with {len(proofs):,} distinct theorem names "
        f"and {len(entries)-len(proofs):,} supporting declarations. It reads the [prior index](../work-intrinsic-phase-growth/Propositions.json)"
        ", the [modulus report](../work-intrinsic-modulus/modulus-audit.json) and the [new audit](script-audit.json) in memory. The reports include generated proofs.",'',
        '| Axioms in the saved reports | Theorems |','| --- | ---: |']
    for group,n in sorted(groups.items(),key=lambda p:len(p[0])):
        lines.append(f"| {', '.join(group) or 'None'} | {n:,} |")
    lines.extend(['',f"All {len(with_axioms):,} entries with axiom dependencies lie outside the new replay. "
        "An empty list permits hypotheses in a theorem statement. "
        "For example, a proof of an implication from a return law does not supply an instance of that law.",'',
        f"The replay covers {ext['proofs']:,} proofs, including {len(terms & set(proofs)):,} from this inventory. "
        "The remaining proof dependencies include internal lemmas and earlier modules without an indexed audit. "
        "The last columns count the indexed proofs used by [script_roots](ScriptRoots.lean) and [paired_squares](TurnAdjoint.lean).",'',
        '| Report | Theorems | With axioms | Replayed | Used by script_roots | Used by paired_squares |',
        '| --- | ---: | ---: | ---: | ---: | ---: |'])
    for i,r in enumerate(reports):
        subset = {n for n,d in proofs.items() if d['audit']==i}
        label = r['path'].rsplit('/',1)[0].replace('work-intrinsic-','') if i else 'original concise copy'
        lines.append(f"| [{label}](../{r['path']}) | {len(subset):,} | {len(subset & with_axioms):,} | {len(subset & terms):,} | {len(subset & core):,} | {len(subset & mixed):,} |")
    lines.extend(['','See the [original audit by namespace](Axioms.md) for the remaining axiom dependencies.'])
    yield 'Propositions.md','\n'.join(lines)+'\n'
    groups = {}
    for name,d in proofs.items():
        if d['audit']!=0: continue
        space = '.'.join(name.split('.')[:2])
        tally = groups.setdefault(space, Counter())
        tally['total']+=1
        if not d['axioms']: tally['empty']+=1
        tally.update(d['axioms'])
    view = ['# Axiom dependencies in the original concise audit','',
        'Each row groups theorem names by their first two components. The last three columns count every use, including transitive uses. '
        'A theorem with several dependencies contributes to several columns. '
        'The counts refer to the original proofs of these exact statements. A new relational formulation can recover related mathematics without proving the original signature.', '',
        'Use `python3 -B inventory.py --axioms Concise.QuadranceSpread` to see the affected statements in a group.', '',
        '| Name prefix | Total | Empty | propext | Quot.sound | Classical.choice |','| --- | ---: | ---: | ---: | ---: | ---: |']
    columns=['total','empty','propext','Quot.sound','Classical.choice']
    for space,c in sorted(groups.items(),key=lambda item:(item[1]['empty']-item[1]['total'],item[0])):
        view.append('| '+space+' | '+' | '.join(str(c[k]) for k in columns)+' |')
    totals=sum(groups.values(),Counter())
    view.append('| **All** | '+' | '.join(f'{totals[k]:,}' for k in columns)+' |')
    yield 'Axioms.md','\n'.join(view)+'\n'

if __name__=='__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('query',nargs='?',default='')
    ap.add_argument('--axioms',action='store_true')
    ap.add_argument('--all-kinds',action='store_true')
    ap.add_argument('--write',action='store_true',help='create the three guides once')
    args = ap.parse_args()
    reports,entries,ext = build()
    for filename,content in guides(reports,entries,ext):
        path = HERE/filename
        if args.write:
            with path.open('x') as f:
                f.write(content)
        require(path.read_text()==content,filename)
    if args.query or args.axioms:
        for n,d in entries.items():
            if args.query.casefold() not in n.casefold() or (args.axioms and not d['axioms']): continue
            if d['kind']!='theorem' and not args.all_kinds: continue
            print(n,reports[d['audit']]['path'],d['signature'],'Axioms '+str(d['axioms']),sep='\n',end='\n\n')
    else:
        print(len(reports),'reports,',sum(r['theorems'] for r in reports),'theorems,',
            sum(r['with_axioms'] for r in reports),'nonempty axiom lists')

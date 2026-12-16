"""Reconcile the archived theorem index and the current kernel replay by full name.
Rebuilding needs the pinned sibling audits. Queries only need the saved index.
"""
from pathlib import Path
import hashlib, json, sys, argparse
from collections import Counter, defaultdict

root = Path(__file__).resolve().parent
dest = root / 'joint-basis.json'
guide = root / 'BASIS.md'

def check(test, msg):
    if not test:
        raise ValueError(msg)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def build():
    sys.path.insert(0, str(root.parent/'work-intrinsic-script-limits'))
    import inventory
    reports, entries, _ = inventory.build()
    for rep in reports:
        digest = sha(root.parent/rep['path'])
        check(rep.setdefault('sha256', digest) == digest, rep['path'])
    old = {n:d for n,d in entries.items() if d['kind']=='theorem'}
    check(len(reports)==42 and len(old)==7343, 'historical scope')
    a = json.loads((root/'joint-audit.json').read_text())
    c = json.loads((root/'joint-closure.json').read_text())
    check(a['replay_input']==c['replay_input'] and set(c['terms'])==set(a['terms']), 'replay')
    check(a['trust']==a['imports']==0 and a['control_rejected'], 'kernel checks')
    check(all(sha(root/k)==v for k,v in a['sources'].items()), 'source hashes')
    check(all(not row['axioms'] and c['terms'][row['name']][2]==row['type'] for row in a['rows']), 'local terms')
    new = {n:(mod,ty) for n,(mod,k,ty) in c['terms'].items() if k=='theorem'}
    check(len(new)==a['proofs'], 'theorem coverage')
    b = json.loads((root/'fold/audit.json').read_text())
    check(b['trust']==b['imports']==0 and b['control_rejected'] and len(b['memberships'])==2, 'supplement checks')
    check(all(sha(root/k)==v for k,v in b['sources'].items()), 'supplement hashes')
    check(b['theorems']==18 and len(b['rows'])==19 and all(not t['axioms'] for t in b['rows']), 'supplement locals')
    delta = set(b['terms']).difference(c['terms'])
    check(delta=={t['name'] for t in b['rows']}, 'supplement coverage')
    check(sum(n in new for n in b['terms'])+b['theorems']==b['proofs'], 'supplement proof overlap')
    for t in b['rows']:
        if t['is_theorem']: new[t['name']]=(t['module'],t['type'])
    both = old.keys() & new.keys()
    for n in both:
        check(not old[n]['axioms'] and old[n]['signature'].strip()==new[n][1].strip(), n)
    check(not any(old[n]['axioms'] for n in old.keys() & c['terms'].keys()), 'earlier axioms')
    records = {}
    for n in sorted(old.keys() | new.keys()):
        prior = old.get(n, {})
        mod,sig = new.get(n,(None,prior.get('signature')))
        records[n] = dict(statement=sig, axioms=sorted(prior.get('axioms',[])),
                          report=prior.get('audit'), replay_module=mod)
    counts = dict(earlier_only=len(old)-len(both), overlap=len(both),
                  replay_only=len(new)-len(both), union=len(records),
                  with_axioms=sum(bool(d['axioms']) for d in records.values()))
    check(counts['with_axioms']==2718, 'earlier dependencies')
    return dict(replay_input=a['replay_input'], supplement_input=b['replay_input'], closure_sha256=sha(root/'joint-closure.json'),
                reports=reports, counts=counts, entries=records)

def render(index):
    c = index['counts']
    reports = index['reports']
    records = index['entries']
    groups = Counter()
    prefixes = defaultdict(Counter)
    per_report = defaultdict(Counter)
    for n,row in records.items():
        deps = row['axioms']
        if row['report'] is None:
            continue
        groups[tuple(deps)] += 1
        t = per_report[row['report']]
        t['earlier'] += 1
        t['axioms'] += bool(deps)
        t['both'] += row['replay_module'] is not None
        g = prefixes['.'.join(n.split('.')[:2])]
        g['with_axioms'] += bool(deps)
        g.update(deps)
    lines = [
        '# Which earlier propositions are in this replay?', '',
        'The [index](joint-basis.json) joins the 42 archived reports checked by the script-limits project '
        'to the [primary replay](joint-closure.json) and [supplement](fold/audit.json). It checks that the supplement adds exactly 18 proofs and one definition to the primary dependency set. Matching requires the full Lean name '
        'and the same printed type after trimming outer whitespace. This is an inventory of these inputs. '
        'It includes generated theorems, upstream lemmas and Lean support. It cannot measure how much of '
        'the mathematical programme is complete.', '',
        '| Scope | Distinct theorem names | With reported axioms |',
        '| --- | ---: | ---: |',
        f"| Earlier reports only | {c['earlier_only']:,} | {c['with_axioms']:,} |",
        f"| In both | {c['overlap']:,} | 0 |",
        f"| Current replay only | {c['replay_only']:,} | 0 |",
        f"| **Union** | **{c['union']:,}** | **{c['with_axioms']:,}** |", '',
        'An empty axiom list permits hypotheses. Every theorem in the replay passed the fresh kernel check. '
        'The older proofs outside the replay retain their archived dependency reports. An equivalent statement '
        'in a new language does not remove dependencies from an earlier proof.', '',
        '## Search offline', '',
        'Run these commands in the extracted folder to see the statements and their provenance.', '',
        '```sh',
        'python3 -B joint_basis.py --query joint_orthogonal',
        'python3 -B joint_basis.py --query fold_source',
        'python3 -B joint_basis.py --query joint_entry',
        'python3 -B joint_basis.py --query joint_threshold',
        'python3 -B joint_basis.py --query Concise.QuadranceSpread --axioms',
        '```', '',
        'A query matches a substring of the full name. In the verification tree, '
        '`python3 -B joint_basis.py` rechecks the source and audit hashes and compares both saved files. '
        'Report paths are relative to the parent verification directory. Indices start at zero.', '',
        '## Earlier dependencies', '',
        '| Exact set in the earlier reports | Theorems |', '| --- | ---: |']
    for deps,count in sorted(groups.items(),key=lambda p:(len(p[0]),p[0])):
        lines.append(f"| {', '.join(deps) or 'None'} | {count:,} |")
    lines += ['', '## Coverage by report', '',
              '| Index | Report | Earlier | With axioms | Replayed |',
              '| ---: | --- | ---: | ---: | ---: |']
    for i,r in enumerate(reports):
        t=per_report[i]
        check((t['earlier'],t['axioms'])==(r['theorems'],r['with_axioms']),r['path'])
        lines.append(f"| {i} | `{r['path']}` | {t['earlier']:,} | {t['axioms']:,} | {t['both']:,} |")
    lines += ['', '## Prefixes with outstanding dependencies', '',
              'Each row uses the first two components of a name. An affected theorem can occur '
              'in several dependency columns.', '',
              '| Prefix | With axioms | propext | Quot.sound | Classical.choice |',
              '| --- | ---: | ---: | ---: | ---: |']
    for p,t in sorted(prefixes.items(),key=lambda x:(-x[1]['with_axioms'],x[0])):
        if t['with_axioms']:
            lines.append(f"| `{p}` | {t['with_axioms']:,} | {t['propext']:,} | {t['Quot.sound']:,} | {t['Classical.choice']:,} |")
    return '\n'.join(lines)+'\n'

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--query',metavar='NAME')
    group.add_argument('--save',action='store_true')
    parser.add_argument('--axioms',action='store_true')
    args=parser.parse_args()
    if args.axioms and args.query is None:
        parser.error('--axioms needs --query')
    if args.query is not None:
        index=json.loads(dest.read_text())
        for n,row in index['entries'].items():
            if args.query.casefold() not in n.casefold() or (args.axioms and not row['axioms']):
                continue
            i=row['report']
            print(n)
            if i is not None:
                print('Saved report',index['reports'][i]['path'])
            if row['replay_module']:
                print('Replayed from',row['replay_module'])
            print(row['statement'],'Axioms '+str(row['axioms']),sep='\n',end='\n\n')
        return
    index=build()
    files=[(dest,json.dumps(index,indent=1,ensure_ascii=False)+'\n'),(guide,render(index))]
    for path,data in files:
        if args.save and not path.exists():
            with path.open('x') as f:
                f.write(data)
        check(path.read_text()==data,path)
    print(len(index['reports']),'reports. Verified counts',index['counts'])

if __name__=='__main__':
    main()

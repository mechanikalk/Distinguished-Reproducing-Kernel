"""Reconcile distinct historical theorem names against three replay inventories."""
from collections import Counter
import argparse
import json
from paired_inventory import ROOT, baseline, require


def read(name):
    return json.loads((ROOT/name).read_bytes())


def reconcile(closure):
    c = read('candidates.json')
    _, basis = baseline()
    reports = basis['reports']
    earlier = {n:v for n,v in basis['entries'].items() if v['report'] is not None}
    energy = read('energy/energy-audit.json')
    supplement = {t['name'] for t in energy['rows']}
    prev = set(c['previous'])
    added = set(c['selected'])
    outside = earlier.keys() - prev - added - supplement
    require(reports == c['reports'] and prev | added == earlier.keys() & closure['terms'].keys(),
            'historical sources')
    require(supplement.isdisjoint(prev | added) and len(supplement)==36 and
            earlier.keys() & set(energy['terms']) <= prev | added | supplement,
            'energy coverage')
    for r in energy['rows']:
        require(r['is_theorem'] and r['type'].strip()==earlier[r['name']]['statement'].strip()
                and not r['axioms'], 'energy type')
    axioms = {n for n in earlier if earlier[n]['axioms']}
    require(axioms <= outside and all(earlier[n]['report']==0 for n in outside), 'external results')
    legacy=read('legacy/legacy-audit.json')
    extra={r['name'] for r in legacy['rows']}
    require(extra==outside-axioms and set(legacy['terms']).isdisjoint(axioms), 'older dependencies')
    groups = [prev, added, supplement, extra, axioms]
    require([len(g) for g in groups]==[2364,1905,36,320,2718], 'distinct totals')
    out = ['# Coverage of the earlier reports', '',
           'The 42 pinned reports list 7,343 distinct theorem names. The primary replay covers '
           '4,269 of them. The energy supplement adds 36 and the isolated historical replay adds 320. '
           'These 4,625 names cover every entry with an empty historical axiom list. The counts '
           'classify each name once. A theorem can have hypotheses and generated equations count as '
           'theorems. Shared dependencies are counted in each kernel log.', '',
           'The [primary types](paired-closure.json), [historical statements](candidates.json), '
           '[energy types](energy/energy-history.json) and [legacy types](legacy/legacy-history.json) '
           'give the individual entries. '
           'Earlier means the name was present in the signed replay. New means a historical theorem '
           'added to the primary replay in this step. Energy counts only additional historical roots. '
           'Legacy covers the separate replay that permits Mathlib and Drk terms. '
           'Axioms counts results with an earlier nonempty axiom list, outside all three replays.', '',
           '| Report | File in verification | Earlier | New | Energy | Legacy | Axioms | Total |',
           '|---:|---|---:|---:|---:|---:|---:|---:|']
    for i,row in enumerate(reports):
        keys = {n for n,v in earlier.items() if v['report']==i}
        ns = [len(keys & g) for g in groups]
        require(sum(ns)==row['theorems']==len(keys) and ns[-1]==row['with_axioms'],row['path'])
        out.append(f"| {i} | `{row['path']}` | " + ' | '.join(map(str,ns+[len(keys)]))+' |')
    out.extend(['| | **Total** | '+' | '.join(map(str,[len(g) for g in groups]+[len(earlier)]))+' |',
        '', '## Historical axiom sets outside all three replays', '',
        'These dependencies were reported by the older checks. Their occurrence in a particular '
        'proof does not establish necessity.', '', '| Axiom names | Theorems |', '|---|---:|'])
    for ax,num in Counter(tuple(earlier[n]['axioms']) for n in axioms).most_common():
        out.append('| '+', '.join('`'+a+'`' for a in ax)+f' | {num} |')
    out.extend(['','## Isolated legacy replay','',
        'These 320 names all come from report 0. Their proof terms use 50 Mathlib declarations '
        'and 206 Drk declarations. See the [external inventory](legacy/legacy-external.md).',
        '', '| Namespace after `Concise` | Theorems |', '|---|---:|'])
    for ns,num in sorted(Counter(n.split('.')[1] for n in outside-axioms).items(),key=lambda p:(-p[1],p[0])):
        out.append(f'| `{ns}` | {num} |')
    return '\n'.join(out)+'\n'


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save', action='store_true')
    args=parser.parse_args()
    result=reconcile(read('paired-closure.json'))
    dest=ROOT/'paired-history.md'
    if args.save:
        dest.write_text(result)
    require(dest.read_text()==result,'coverage mismatch')
    print('Reconciled all 7,343 earlier theorem names across 42 reports.')

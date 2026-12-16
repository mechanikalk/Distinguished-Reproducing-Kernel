"""Separate audited legacy statements from proofs by their axiom dependency sets."""
from collections import Counter
import argparse
import re
import json
from paired_inventory import ROOT, require,sha
from legacy.scan import run


def target():
    candidates=json.loads((ROOT/'candidates.json').read_bytes())
    return {n:r['axioms'] for n,r in candidates['residual'].items() if r['axioms']}


def code():
    names=sorted(target())
    src=(ROOT/'remaining-template.txt').read_text()
    directives='\n'.join('private abbrev ResidualName.probe'+str(i)+' := @'+n for i,n in enumerate(names) if re.search(r'\.(eq_\w+|congr_simp)$',n))
    return src.replace('NAMES',' '.join(names)).replace('CAPPERS',directives)


def collect():
    src=code()
    out=run(src)
    rows={}
    for line in out.splitlines():
        require(line.startswith('DEP '),line[:300])
        entry=json.loads(line[4:])
        n=entry.pop('name')
        require(n not in rows,n)
        rows[n]=entry
    return dict(input_sha256=sha(src.encode()),rows=rows)


def validate(report):
    require(report['input_sha256']==sha(code().encode()),'legacy input')
    rows=report['rows']
    expected=target()
    require(len(expected)==2718 and expected.keys()==rows.keys(),'remaining names')
    for n,v in rows.items():
        require(sorted(v['full'])==sorted(expected[n]) and set(v['type'])<=set(v['full']),n)
    counts=Counter((tuple(r['type']),tuple(r['full'])) for r in rows.values())
    return counts


def summary(report):
    counts=validate(report)
    rows=report['rows']
    empty=[n for n,v in rows.items() if not v['type']]
    out=['# Which older statements can keep their current definitions?', '',
         'The [separate audit](remaining-axioms.json) starts from the 2,718 old theorem names '
         'with nonempty axiom lists. It loads the earlier library, including Mathlib and Drk, '
         'and follows the definitions used in each theorem type. It then checks the combined '
         'type and proof dependencies against the earlier report for each name.', '',
         f'For **{len(empty):,} theorems**, the type has no declared axiom dependency. '
         'These are candidates for new proofs of the original statements. '
         f'For **{len(rows)-len(empty):,}**, at least one dependency already enters through '
         'the statement as currently encoded. A different proof alone would retain that dependency. '
         'These counts describe the current encoding and say nothing about logical necessity.', '',
         '| Dependencies of the type | Dependencies including the proof | Count |',
         '|---|---|---:|']
    def show(values):
        return ', '.join('`'+n+'`' for n in sorted(values)) or 'None'
    for (ty,full),num in sorted(counts.items()):
        out.append(f'| {show(ty)} | {show(full)} | {num} |')
    helpers=('_simp_', '_proof_', 'eq_', 'injEq', '_unary', 'induct_unfolding')
    candidates=[n for n in empty if not any(part.startswith(helpers) for part in n.split('.'))]
    require(len(candidates)==37 and sum('._simp_' in n for n in empty)==158 and
            sum('._proof_' in n for n in empty)==94, 'helper names')
    require(len([n for n in empty if n.startswith('Concise.QuadranceSpread.')])==36 and
            all('._simp_' in n for n in empty if n.startswith('Concise.QuadranceSpread.')), 'quadrance helpers')
    out.extend(['','## Proof names to inspect first','',
         'The 302 names include 158 `_simp_` and 94 `_proof_` helpers. All 36 entries in '
         '`QuadranceSpread` in this group are simplifier helpers. Some such statements assert '
         'equality of propositions. A direct proof of an equivalent geometric fact could avoid '
         'needing such an equality. An empty type axiom list alone does not guarantee a new proof.', '',
         'Filtering parts of names beginning with `_simp_`, `_proof_`, `eq_`, `injEq`, `_unary` '
         'or `induct_unfolding` leaves 37 names. This naming filter only prioritizes the list. '
         'It leaves all audit counts unchanged.', ''])
    out.extend(['- `'+n+'`' for n in sorted(candidates)])
    if empty:
        out.extend(['','## All 302 names by namespace, including helpers','',
              '| Namespace after `Concise` | Count |','|---|---:|'])
        for k,v in sorted(Counter(n.split('.')[1] for n in empty).items(),key=lambda item:(-item[1],item[0])):
            out.append(f'| `{k}` | {v} |')
    out.extend(['','This is a diagnostic query using the earlier dependency graph routines. '
         'The [primary kernel replay](paired-replay.log) and the historical supplements do not '
         'submit any of these 2,718 proofs.', ''])
    return '\n'.join(out)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save',action='store_true')
    args=parser.parse_args()
    result=collect()
    print(validate(result))
    target_path=ROOT/'remaining-axioms.json'
    if args.save:
        target_path.write_text(json.dumps(result,indent=1,ensure_ascii=False)+'\n')
    require(json.loads(target_path.read_bytes())==result,'legacy type audit')
    doc=ROOT/'remaining-axioms.md'
    if args.save:
        doc.write_text(summary(result))
    require(doc.read_text()==summary(result),'legacy diagnostic')

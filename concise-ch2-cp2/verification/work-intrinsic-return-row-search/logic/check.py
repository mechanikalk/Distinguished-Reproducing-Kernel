"""Read small files and stream the historical ledger. No compiler or build commands."""
from pathlib import Path
from itertools import product
from collections import Counter
import csv
import hashlib
import json
import re
import sys

HERE = Path(__file__).resolve().parent
VER = HERE.parents[1]
LAB = VER / 'work-intrinsic-return-history-lab'
LEDGER = VER / 'work-intrinsic-return-row-orbit/historical.tsv'
INDEX = VER / 'work-intrinsic-symmetry-core/logic/logic-index.md'
PINS = {
    LAB / 'ReturnFiniteRules.lean': '9fb7d4dd6827ac803ece5a562c07d28fafa7d8cddc6ad86bfec50b85f78112cd',
    LAB / 'Boundary.lean': '5bcb1fba1c84f95649a858fdd18b17b7c5c02ad98e02e78abb71a2e1ec120395',
    LAB / 'prior/legacy-input.txt': 'af560a4596b9cb7d1d2cc1ff59c9c05985472a34947aba6e44b7efb6a0278a56',
    LAB / 'prior/targets.json': '0da97af08e03b477ccbfe19c5436e9e05173bcc33ca2bf2739134d8b06ba5516',
    LEDGER: '82ad953d8af1ec438ccee10acb6ef70135726da90e9c614d5bf94f5046f8b76f',
    INDEX: '8410e0deab6504958fdd7c6c166f5b5ed979824f887f3d2c5c080e7674b059ec',
}

def need(condition, message):
    if not condition:
        raise ValueError(message)

def pins():
    for path, digest in PINS.items():
        h = hashlib.sha256()
        with path.open('rb') as stream:
            for block in iter(lambda: stream.read(65536), b''):
                h.update(block)
        need(h.hexdigest() == digest, path.name)

def historical():
    targets = json.loads((LAB / 'prior/targets.json').read_text())
    need(len(targets) == 172, 'historical target count')
    rows = re.findall(r'^\| \x60([^\x60]+)\x60 \| (raw\d+) \| (Proved|Pending) \|',
                      INDEX.read_text(), re.M)
    index = {name: (group, status) for name, group, status in rows}
    need(len(index) == len(rows) == 162, 'logic index')
    report = ['test\tgroup\tbiconditional_in_index\tliteral_in_ledger\tname']
    groups, counts, kinds = {}, Counter(), Counter()
    with LEDGER.open() as stream:
        for row in csv.DictReader(stream, delimiter='\t'):
            if row['prior_class'] != 'open_filtered':
                continue
            name = row['name']
            test, kind = targets[name]
            group, status = index[name]
            need(kind == 'open_filtered' and row['open_comparison'] == 'True', name)
            need(row['checked_type_axioms'] == 'none', 'signature ' + name)
            need(re.fullmatch(r'Concise\.Front\.Filter\.t\d{3}', test), test)
            title, body = row['historical_statement'].split(' : ', 1)
            need(title.lstrip('@').split('.{')[0] == name, title)
            need(groups.setdefault(group, body) == body, group)
            counts[status] += 1
            kinds[row['type_finding']] += 1
            report.append('\t'.join([test.split('.')[-1], group, status, 'open', name]))
    need(len(groups) == len(set(groups.values())) == 33, 'printed forms')
    need(counts == {'Proved': 151, 'Pending': 2}, counts)
    need(kinds == {'prop_eq_mathlib': 75, 'prop_eq_nat_bool': 61, 'prop_eq_strict': 17}, kinds)
    need([r.split('\t')[0] for r in sorted(report[1:])] ==
         [f't{i:03d}' for i in range(1,154)], 'gap or duplicate')
    print('153 open literal equalities in 33 forms. Indexed biconditionals: 151 proved, 2 pending.')
    return '\n'.join(report[:1]+sorted(report[1:]))+'\n'

def sources(verbose=True):
    small = (HERE/'MixedRows.lean').read_text()
    bridge = (HERE/'Comparison.lean').read_text()
    prior = (LAB/'ReturnFiniteRules.lean').read_text()
    boundary = (LAB/'Boundary.lean').read_text()
    legacy = (LAB/'prior/legacy-input.txt').read_text()
    need(re.findall(r'^import (.*)', small, re.M) == ['ReturnFiniteRules'], 'core import')
    need(re.findall(r'^import (.*)', prior, re.M) == ['Init'], 'upstream import')
    need(not re.search('^import ',bridge,re.M), 'fragment import')
    need(legacy.count('end Concise.Front.Filter') == 1, 'historical insertion point')
    need(small.count('namespace Concise.MixedRows') == small.count('end Concise.MixedRows') == 1,
         'namespace')
    def block(code, name):
        return code.split('def '+name+' : Prop :=',1)[1].split('\n\n',1)[0]
    need(block(bridge,'tailRemainder') ==
         block(boundary,'finiteRemainder').replace('mixedLabels','MixedRows.tailTest'),
         'unintended condition change')
    def statement(code, name):
        return code.split('theorem '+name,1)[1].split(' := by',1)[0]
    need(statement(bridge, 'tailCalibration') ==
         statement(boundary,'finiteCalibration').replace('finiteRemainder','tailRemainder'),
         'check instances and hypotheses')
    supplied = set(re.findall(r'^theorem (\w+)', prior, re.M))
    need(set(re.findall(r'FiniteRules\.(\w+)',small)) <= supplied, 'earlier lemma')
    starts = ['module\tline\tkind\tname\tstatus']
    kinds = Counter()
    for mod, ns, code in [('MixedRows','Concise.MixedRows',small),
                          ('Comparison','Concise.Front.Filter',bridge)]:
        need(not re.search(r'\b(axiom|admit|sorry|partial|unsafe|noncomputable|native_decide|'
                           r'propext|funext|Classical|Quot|congrArg₂)\b', code), mod)
        names = []
        for line, text in enumerate(code.splitlines(), 1):
            decl = re.match(r'^(theorem|def) (\w+)',text)
            if decl:
                kind, name = decl.groups()
                names.append(name)
                kinds[kind] += 1
                starts.append(f'{mod}\t{line}\t{kind}\t{ns}.{name}\tpending')
        need(len(set(names)) == len(names),mod)
        need(names == re.findall(r'^#print axioms (\w+)$',code,re.M),mod+' audit coverage')
    if verbose:
        print(f"Source scan: {kinds['theorem']} theorems, {kinds['def']} definitions. See paths/reflection.py for replay status.")
    return '\n'.join(starts)+'\n'

# An abstract calculation on rows, with two distinct codes per truth value.
# Infinitely recurring codes and the exceptional finite codes are kept separate.
W, F, D, U = range(4)
def row(exceptions, recurring=()):
    if any(x <= F for x in recurring) and any(x > F for x in recurring):
        return W
    return min((*exceptions,*recurring), default=U)

def examples():
    n = 0
    for size in range(5):
        for p in product((F,D,U), repeat=size):
            for flags in product((False,True),repeat=size):
                guarded = tuple(v if g else U for v,g in zip(p,flags))
                for length in range(4):
                    for xs in product(range(size),repeat=length):
                        before = row(tuple(v if i in xs else guarded[i] for i,v in enumerate(p)))
                        after = row(guarded)
                        for i in reversed(xs):
                            after = min(p[i],after)
                        need(before == after, 'guarded extraction')
                        n += 1
    # Arbitrary single changes to a finite prefix preserve the set of recurring
    # codes. Exhaust all subsets of codes and possible values at the changed site.
    checks = 0
    for mask in range(16):
        recurring = tuple(k for k in range(4) if mask & (1 << k))
        for rest, value, enabled in product(range(4),range(4),(False,True)):
            old = row((rest,value if enabled else U),recurring)
            new = row((rest,value),recurring)
            need(new == min(value,old), 'insertion')
            checks += 1
    need(row((), (F,D)) == W != F, 'persistent failure')
    need(row((F,), (D,)) == row((D,), (F,)) == F, 'finite exceptions')
    print(f'{n} finite cases, {checks} insertion cases. The alternating row has a distinct false code.')

if __name__ == '__main__':
    need(sys.argv[1:] in ([],['--refresh']), 'expected --refresh or no arguments')
    pins()
    reports = {'helpers.tsv': historical(), 'inventory.tsv': sources()}
    examples()
    for name, data in reports.items():
        file = HERE / name
        if sys.argv[1:]:
            file.write_text(data)
        need(file.read_text() == data, name)

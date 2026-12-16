"""Check displayed signature overlap and record the scope of historical comparisons."""
from pathlib import Path
import argparse
import collections
import gzip
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
PREV = ROOT.parent / 'work-intrinsic-return-contact-projection'
prior = PREV / 'prior'
raw = gzip.decompress((prior / 'historical-types.json.gz').read_bytes())
assert hashlib.sha256(raw).hexdigest() == '7eb05d8b577eefd63d71101582d4cc48757c605dfe28f33d22d2fa306359cf6d'
old = json.loads(raw)['entries']
ledger = json.loads((prior / 'coherence-history.json').read_bytes())['classes']
pending = {k: old[k] for k, tag in ledger.items() if tag.startswith('open_')}
current = json.loads(gzip.decompress((PREV / 'projection-audit.json.gz').read_bytes()))['entries']
replayed = {row[0] for row in current}
assert len(pending) == 2435 and len(old) == 7343


def body(name, item):
    # Report 0 prefixes names, later reports may give the type directly.
    prefix = r'^@?' + re.escape(name) + r'(?:\.\{[^}]*\})?\s*:\s*'
    return re.sub(prefix, '', item['statement'], count=1)


def clean(s):
    return ' '.join(s.split())


def classes(expr, name):
    mentioned = set(re.findall(r"\b(?:Concise|Drk)(?:\.[\w']+)+", expr))
    absent = sorted(mentioned - replayed)
    if absent:
        return 'unreplayed-name', absent[0]
    real = re.search(r'\b(Complex|Real)\b', expr)
    if real:
        return 'scalar-name', real.group(1)
    if '._simp' in name:
        return 'generated-simp', name.rsplit('.', 1)[1]
    return 'other', name


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save', action='store_true')
    args = parser.parse_args()
    clean_old = {clean(body(n, v)) for n, v in old.items() if not v['axioms']}
    projected = {clean(row[3]) for row in current if row[2] == 'theorem'}
    rows = ['name\tclass\tfirst_witness\told_printed_match\tcurrent_printed_match']
    counts = collections.Counter()
    for name in sorted(pending):
        expr = body(name, pending[name])
        assert expr != pending[name]['statement'], name
        kind, witness = classes(expr, name)
        counts[kind] += 1
        key = clean(expr)
        rows.append('\t'.join([name, kind, witness, str(key in clean_old), str(key in projected)]))
    assert not (set(pending) & replayed)
    assert not any('True' in row.split('\t')[-2:] for row in rows[1:])
    print(dict(counts))
    print('Other names', [r.split('\t')[0] for r in rows if '\tother\t' in r])
    print('Historical propext-only auxiliaries', collections.Counter(
        '_simp' if '._simp' in n else 'injEq' if n.endswith('.injEq') else 'other'
        for n, v in pending.items() if v['axioms'] == ['propext']))
    print('No matching printed type bodies in the two comparison sets')
    out = ROOT / 'signature-check.tsv'
    result = '\n'.join(rows) + '\n'
    if args.save:
        out.write_text(result)
    elif out.read_text() != result:
        raise SystemExit('Signature comparison changed')


if __name__ == '__main__':
    main()


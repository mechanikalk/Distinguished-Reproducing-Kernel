"""Inspect one manuscript claim or a recorded theorem and its model application."""
import argparse
import gzip
import json

from check import ROOT, check, current, digest, history, inventory, keyed, premise_uses, table

ALIAS = ('Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.'
         'Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.')


def route(bits, size):
    # At each node, the left block is the largest power of two strictly
    # less than the current width. Even a final unpaired leaf is reachable.
    start = 0
    for bit in bits:
        check(bit in '01' and size>1, 'invalid path')
        left = 1 << ((size-1).bit_length()-1)
        if bit == '1':
            start += left
            size -= left
        else:
            size = left
    check(size==1, 'incomplete path')
    return start


def records(directory):
    totals = json.loads((directory/'totals.json').read_bytes())
    raw = gzip.decompress((directory/'kernel.json.gz').read_bytes())
    check(digest(raw)==totals['ledger_sha256'], 'changed kernel ledger')
    rows,proofs,_,_,count,book = json.loads(raw)
    sig = {name:s for name,k,s,_,_ in rows if k=='theorem'}
    projections = table((directory/'projections.tsv').read_text())
    applications = keyed(table((directory/'applications.tsv').read_text()), 'theorem')
    check(len(projections)==len(sig)==len(proofs)==len(applications)==count, 'incomplete index')
    result = {}
    used = set(book[5][1])
    for i,r in enumerate(projections):
        name = proofs[i][0]
        short = name.removeprefix(ALIAS)
        bits = r['path_from_root']
        check(route(bits,count)==i and int(r['position'])==i+1 and short==r['theorem'] and
              book[5][0][i]==[name,bits] and int(r['used_for_application'])==(name in used),
              'index does not recover the original leaf')
        result[name] = (r,applications[short],sig[name])
    return result


def lookup(items,query):
    if query in items:
        return query
    if query.startswith('@'):
        n = route(query[1:], len(items))
        return list(items)[n]
    names = [n for n in items if n.endswith('.'+query)]
    if len(names)!=1:
        raise ValueError('Use a unique suffix or full name. Matches '+str(len(names))+'\n'+'\n'.join(names[:10]))
    return names[0]


def describe_item(reports, query):
    matches = [r for r in table(reports['items.tsv']) if query in (r['key'],r['id'])]
    check(len(matches)==1, 'expected one manuscript key or identifier')
    item = matches[0]
    key = item['key']
    def related(filename):
        return [r for r in table(reports[filename]) if r['key']==key]
    conditions = related('conditions.tsv')
    links = related('links.tsv')
    internal = related('internal.tsv')
    check(len(conditions)==int(item['condition_rows']) and
          all(r['item_id']==item['id'] for r in conditions+internal), 'inconsistent item join')
    parts = [f"{key}  {item['id']}  lines {item['lines']}", item['title'],
             f"Earlier status  {item['prior_concise_status']}",
             f"Exact source correspondence  {item['new_exact_source_status']}",
             f"\nHistorical conditions ({len(conditions)})"]
    for r in conditions:
        parts.append(f"  {r['origin']}  {r['text']}")
    parts.append(f"\nHistorical references ({len(links)})")
    for r in links:
        parts.append(f"  {r['role']}  {r['declaration']}  prior axioms {r['prior_axioms']}")
    parts.append(f"\nCurrent internal comparisons ({len(internal)})")
    for r in internal:
        name = r['theorem'].removeprefix(ALIAS)
        parts.extend([f"  {name}  [{r['convention']}]",
                      f"    {r['recovered_statement']}",
                      f"    Supplied  {r['supplied']}",
                      f"    Remaining  {r['domain']}",
                      f"    External correspondence  {r['external_correspondence']}"])
    return '\n'.join(parts)


def describe_premise(ledger, query):
    """Report proof input positions without conflating equal-looking statements."""
    _,proofs,applied,_ = ledger
    uses = list(premise_uses(proofs,applied))
    name = lookup(dict.fromkeys(row[0] for row in uses),query)
    rows = [row for row in uses if row[0]==name]
    used = sum(row[-1] for row in rows)
    out = [name, f'Occurrences {len(rows)}    Supplied {used}    Remaining {len(rows)-used}']
    for _,theorem,position,variable,fixed in sorted(rows,key=lambda r:(r[-1],r[1],r[2])):
        out.append(f'{"supplied" if fixed else "remaining"}  {theorem.removeprefix(ALIAS)}  {position}.{variable}')
    return '\n'.join(out)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('theorem',help='Name, unique suffix, @ followed by projection bits, or manuscript key with --item')
    mode = p.add_mutually_exclusive_group()
    mode.add_argument('--native',action='store_true',help='Use the independent arithmetic inventory')
    mode.add_argument('--historical',action='store_true',help='Show the earlier statement by name or suffix')
    mode.add_argument('--item',action='store_true',help='Compare a source item by numeric key or identifier')
    mode.add_argument('--premise',action='store_true',help='Find every use of a proof input by head or unique suffix')
    args = p.parse_args()
    directory = ROOT/'verification'/('native' if args.native else '')
    try:
        if args.premise:
            print(describe_premise(current(directory),args.theorem))
            return
        if args.item:
            print(describe_item(inventory(history(), current(directory)), args.theorem))
            return
        if args.historical:
            if args.theorem.startswith('@'):
                p.error('Projection paths apply only to the current records.')
            data = history()
            source = keyed(data['source-statements'], 'name')
            name = lookup(source,args.theorem)
            prior = keyed(data['history-coverage'], 'name')[name]
            print('Historical record only')
            for field in ['type_finding','historical_proof_axioms','checked_type_axioms',
                          'open_comparison','equality_group','indexed_iff']:
                print(field,prior[field])
            print(source[name]['historical_statement'])
            return
        items = records(directory)
        name = lookup(items,args.theorem)
    except ValueError as exc:
        p.error(str(exc))
    meta, actual, statement = items[name]
    print(name)
    print('Position', meta['position'], 'of', len(items), '   Path', '@'+meta['path_from_root'])
    print('Supplied parameters     ', actual['fixed_parameters'])
    print('Supplied propositions   ', actual['supplied_propositions'])
    print('Remaining parameters    ', actual['remaining_parameters'])
    print('Remaining propositions  ', actual['remaining_propositions'])
    print('\nOriginal statement in the kernel ledger\n')
    print(statement)


if __name__=='__main__':
    main()

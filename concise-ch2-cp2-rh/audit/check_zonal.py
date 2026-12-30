"""Check the one-table extension independently of historical analytic files."""
from pathlib import Path
import argparse
import csv
import gzip
import hashlib
import json
import os
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import verify
from verify import require

OUT = ROOT / 'verification' / 'zonal'
ZONAL = tuple('RHZonal' + x for x in """
Coordinate Difference Density Symbol Geometry
Label Interval Step Sequence Termination Rational Denominator Clear
Factors FactorUnique First Flux Unique Enumeration Grid Bands
Presentation Restart Transport Orbit Casimir Reflection Split Return
""".split())
NATIVE = 'zonal_from_datum'
FORWARD = 'zonal_return_from_datum'
CLOSED = 'zonal_return_model'


def sources(base):
    old = list(base.CHAPTERS) + list(verify.LOCAL)
    order = old + list(ZONAL)
    require(set(ROOT.glob('RHZonal*.lean')) == {ROOT / (m+'.lean') for m in ZONAL},
            'unexpected zonal source list')
    named, need = {}, {'RHZonalReturn'}
    for m in reversed(order[len(base.CHAPTERS):]):
        if m not in need:
            continue
        src = (ROOT / (m+'.lean')).read_text()
        imports = re.findall(r'^import ([\w.]+)$', src, re.M)
        require(all(d in order[:order.index(m)] for d in imports), 'bad import in ' + m)
        need.update(imports)
        if m not in ZONAL:
            continue
        decls = re.findall(r'^(def|theorem) (\w+)', src, re.M)
        require([n for _, n in decls] == re.findall(r'^#print axioms (\w+)$', src, re.M),
                'incomplete axiom listing in ' + m)
        for kind, n in decls:
            require(n not in named, 'duplicate name ' + n)
            named[n] = [m, 'definition' if kind == 'def' else kind]
    require(set(ZONAL) <= need, 'unreachable module')
    return [m for m in verify.LOCAL if m in need] + list(ZONAL), named


def run(base, modules, ns):
    fd = base.guard.exclusive(base.guard.LOCK)
    try:
        base.BUILD.mkdir(exist_ok=True, parents=True)
        os.chdir(base.BUILD)
        base.prepare()
        verify.height_data(base.BUILD)
        print('One worker, RSS limit', base.BUDGET, 'MiB', flush=True)
        cache = {}
        audit = (base.ROOT/'tools/Audit.lean').read_text()
        for m in base.CHAPTERS:
            base.build(m, cache, fd, False)
        base.ROOT = ROOT
        base.CHAPTERS = [*base.CHAPTERS, *modules]
        for m in modules:
            base.build(m, cache, fd, False)
        # Keep the checkpoint collector, negative test, kernel replay,
        # binder checks and recording code. Isolate the input/output paths.
        driver = 'import RHZonalReturn\n' + audit
        for name in ['roots', 'groups', 'audit.json']:
            require(driver.count('"'+name+'"') == 1, 'unexpected driver')
            driver = driver.replace('"'+name+'"', '"zonal-'+name+'"')
        (base.BUILD/'ZonalCheck.lean').write_text(driver)
        write = ns.removesuffix('RH.') + 'hs_member_write'
        (base.BUILD/'zonal-roots').write_text(ns+CLOSED+'\n'+write)
        (base.BUILD/'zonal-groups').write_text('native '+ns+NATIVE+'\ncomparison '+ns+FORWARD)
        cmd = base.guard.command(str(base.LEAN), [*base.FLAGS, '-R', '.', 'ZonalCheck.lean'])
        require(base.guard.supervise(cmd, fd) == 0, 'zonal replay failed')
        return (base.BUILD/'zonal-audit.json').read_bytes()
    finally:
        os.close(fd)


def report(raw, ns, modules, named):
    rows, binders, groups, extra, count = json.loads(raw)
    data = {n:(k,ty,ds) for n,k,ty,ds,_ in rows}
    props = {n:args for n,args,_ in binders}
    require(len(rows) == len(data) and len(props) == len(binders) == count, 'duplicate entries')
    require(set(props) == {n for n,(k,_,_) in data.items() if k == 'theorem'}, 'unrecorded result')
    require(all(k in ('theorem','definition','inductive','constructor','recursor') and
                not n.startswith(('Mathlib','Drk','sorryAx')) for n,(k,_,_) in data.items()),
            'forbidden declaration')
    def closure(root):
        seen, todo = set(), [ns+root]
        while todo:
            n = todo.pop()
            if n not in seen:
                seen.add(n)
                todo.extend(data[n][2])
        return seen
    native, forward, model = map(closure, (NATIVE, FORWARD, CLOSED))
    require(native <= forward <= model, 'broken order of proof dependencies')
    require({k for k, *_ in groups} == {'native', 'comparison'}, 'missing replay group')
    for key, total, proofs, _ in groups:
        reach = native if key == 'native' else forward
        require(len(reach) <= total and len(set(props) & reach) == proofs, 'wrong group ' + key)
    with (ROOT/'scope/claims.tsv').open() as f:
        known = {r['key'] for r in csv.DictReader(f, delimiter='\t') if r['source'] == 'CDI'}
    with (ROOT/'scope/zonal.tsv').open() as f:
        tabs = list(csv.DictReader(f, delimiter='\t'))
    require(len(tabs) == len({r['key'] for r in tabs}) == 9, 'bad comparison list')
    for row in tabs:
        require(row['key'] in known and row['internal_result'] and row['boundary'], 'bad reference')
        for n in row['theorems'].split(','):
            require(n in named and ns+n in native and ns+n in props, 'missing comparison ' + n)
    for n in forward:
        require(n.split('.')[0] not in ('Nat','Int','Float','Real','Complex'), 'external scalar ' + n)
        require(n.rsplit('.',1)[-1].lower() not in ('sin','cos','tan','arctan','exp','log','zeta'),
                'analytic operation ' + n)
    for n in ('Casimir','Critical','ZonalSplit','zonal_split'):
        require(ns+n not in native and ns+n in forward, 'unexpected comparison dependency ' + n)
    for n in ('hs_group_duality','hs_exact_scale_relation','hs_exact_decode','un_orbit'):
        require(ns.removesuffix('RH.')+n in native, 'missing upstream result ' + n)
    for root in (NATIVE, FORWARD, CLOSED):
        hyp = [head for _,p,head,_ in props[ns+root] if p]
        require(hyp == ([] if root == CLOSED else ['Concise.ContactInput.datum']),
                'unexpected hypotheses in '+root+' '+repr(hyp))
    lines = ['module\tkind\tname\tfirst_use\tproposition_inputs\tlocal_dependencies']
    for n,(m,k) in sorted(named.items()):
        full = ns+n
        require(full in model, 'declaration unreachable from model ' + n)
        require(data[full][0] == k, 'kind mismatch ' + n)
        scope = 'native' if full in native else 'comparison' if full in forward else 'model'
        inputs = [var+'='+head for var,p,head,_ in props.get(full,[]) if p]
        local = sorted(d[len(ns):] for d in data[full][2] if d.startswith(ns) and d[len(ns):] in named)
        lines.append('\t'.join([m,k,n,scope,','.join(inputs) or '-',','.join(local) or '-']))
    totals = dict(checkpoint=verify.BASE, modules=len(ZONAL), definitions=len(named) -
                  sum(k == 'theorem' for _,k in named.values()),
                  theorems=sum(k == 'theorem' for _,k in named.values()),
                  declarations=len(rows), recordings=count, extra_recursors=extra,
                  profiles=groups, kernel_sha256=hashlib.sha256(raw).hexdigest(),
                  sources={m: hashlib.sha256((ROOT/(m+'.lean')).read_bytes()).hexdigest()
                           for m in modules})
    return {'inventory.tsv': ('\n'.join(lines)+'\n').encode(),
            'totals.json': (json.dumps(totals,indent=2,sort_keys=True)+'\n').encode()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inventory', action='store_true', help='inspect saved replay without Lean')
    parser.add_argument('--refresh', action='store_true', help='replay and replace the zonal ledger')
    args = parser.parse_args()
    require(not (args.refresh and args.inventory), 'select one mode')
    base = verify.foundation()
    import replay
    modules, named = sources(base)
    raw = gzip.decompress((OUT/'kernel.json.gz').read_bytes()) if args.inventory else run(base,modules,replay.NS)
    reports = report(raw,replay.NS,modules,named)
    if args.refresh:
        OUT.mkdir(parents=True, exist_ok=True)
        (OUT/'kernel.json.gz').write_bytes(gzip.compress(raw,mtime=0))
        for name,content in reports.items():
            (OUT/name).write_bytes(content)
    for name,content in reports.items():
        require((OUT/name).read_bytes() == content, 'changed zonal ledger '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes()) == raw, 'kernel ledger mismatch')
    print('Verified all',len(named),'new declarations from one model. Native and comparison roots each take only the datum.')
    if args.inventory:
        print('Saved results checked. No Lean process started.')


if __name__ == '__main__':
    main()

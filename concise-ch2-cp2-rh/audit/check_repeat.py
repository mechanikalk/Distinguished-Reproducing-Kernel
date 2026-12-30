"""Replay the two reproduction tests and their consequences in an empty kernel."""
from pathlib import Path
import argparse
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

from check_frame import FRAME, ZONAL, frame_data

from check_calibration import CAL

from check_nine import NINE

OUT = ROOT/'verification'/'repeat'
REPEAT = tuple('RHRepeat'+name for name in """
Reading Table Test Reverse Force Scalar Supply Unique Growth Cubic Labels Stages
Mirror Next Agreement Nine Modulus Unordered Free Branches Partition Closure
""".split())
PROFILES = {
    'primitive': ['Contact.Reproduce', 'Contact.Stage', 'Contact.Return'],
    'square': ['repeat_scalar', 'repeat_axis', 'repeat_closure'],
    'growth': ['repeat_growth'],
    'support': ['repeat_support'],
    'comparison': ['repeat_return', 'repeat_stages', 'repeat_strict', 'repeat_all'],
    'unordered': ['repeat_free'],
    'doubling': ['repeat_children', 'repeat_partition'],
    'nine': ['repeat_nine_record'],
    'recovery': ['repeat_recover'],
    'existence': ['repeat_model'],
}
ROOTS = ('repeat_model', 'repeat_recover', 'repeat_nine_record', 'repeat_scalar', 'repeat_axis')
CONTACT = {'Motion', 'Paired', 'Match', 'Reproduce', 'Opposite', 'Echo', 'Return', 'Next', 'Stage'}


def full_name(ns, n):
    if n.startswith('Contact.'):
        return n
    return ('Contact.' if n in CONTACT else ns)+n


def sources(base):
    old = [*verify.LOCAL, *ZONAL, *FRAME, *CAL, *NINE]
    order = [*base.CHAPTERS, *old, *REPEAT]
    require({f.stem for f in ROOT.glob('RHRepeat*.lean')} == set(REPEAT), 'unexpected sources')
    named, need = {}, {'RHRepeatClosure'}
    for m in reversed([*old, *REPEAT]):
        if m not in need:
            continue
        src = (ROOT/(m+'.lean')).read_text()
        imports = re.findall(r'^import ([\w.]+)$', src, re.M)
        require(all(d == 'Init' or d in order[:order.index(m)] for d in imports), 'import in '+m)
        need.update(imports)
        if m not in REPEAT:
            continue
        decls = re.findall(r'^(def|inductive|abbrev|theorem) (\w+)', src, re.M)
        require([n for _, n in decls] == re.findall(r'^#print axioms (\w+)$', src, re.M),
                'missing axiom listing in '+m)
        for kind, n in decls:
            require(n not in named, 'duplicate '+n)
            named[n] = [m, 'definition' if kind in ('abbrev','def') else kind]
    require(set(REPEAT) <= need, 'unreachable module')
    return [m for m in old if m in need] + list(REPEAT), named


def run(base, modules, ns):
    fd = base.guard.exclusive(base.guard.LOCK)
    try:
        base.BUILD.mkdir(exist_ok=True, parents=True)
        os.chdir(base.BUILD)
        base.prepare()
        verify.height_data(base.BUILD)
        frame_data(base.BUILD)
        print('One worker, RSS limit', base.BUDGET, 'MiB', flush=True)
        cache = {}
        audit = (base.ROOT/'tools/Audit.lean').read_text()
        for m in base.CHAPTERS:
            base.build(m, cache, fd, False)
        base.ROOT = ROOT
        base.CHAPTERS = [*base.CHAPTERS, *modules]
        for m in modules:
            base.build(m, cache, fd, m == 'RHFrameEvidence')
        # Keep the checkpoint collector, negative test, kernel replay,
        # binder checks and recording code. Isolate the input/output paths.
        driver = 'import RHRepeatClosure\n' + audit
        for name in ['roots', 'groups', 'audit.json']:
            require(driver.count('"'+name+'"') == 1, 'unexpected driver')
            driver = driver.replace('"'+name+'"', '"repeat-'+name+'"')
        (base.BUILD/'RepeatCheck.lean').write_text(driver)
        write = ns.removesuffix('RH.')+'hs_member_write'
        roots = [ns+n for n in ROOTS] + [write]
        (base.BUILD/'repeat-roots').write_text('\n'.join(roots))
        (base.BUILD/'repeat-groups').write_text('\n'.join(
            ' '.join([label]+[full_name(ns,n) for n in roots]) for label,roots in PROFILES.items()))
        cmd = base.guard.command(str(base.LEAN), [*base.FLAGS, '-R', '.', 'RepeatCheck.lean'])
        require(base.guard.supervise(cmd, fd) == 0, 'repeat replay failed')
        return (base.BUILD/'repeat-audit.json').read_bytes()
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
        seen, todo = set(), [root if root.startswith('Contact.') else ns+root]
        while todo:
            n = todo.pop()
            if n not in seen:
                seen.add(n)
                todo.extend(data[n][2])
        return seen
    model = set.union(*(closure(n) for n in ROOTS))
    checks = {key:set.union(*(closure(n) for n in names)) for key,names in PROFILES.items()}
    require(set(checks) == {key for key,*_ in groups}, 'missing replay group')
    for key,total,proofs,_ in groups:
        reach = checks[key]
        require(reach <= model, 'disconnected profile '+key)
        require(len(reach) <= total and len(set(props) & reach) == proofs, 'wrong group '+key)
    joint = ns.removesuffix('RH.')
    for name, expected in {
        'repeat_model': [], 'repeat_nine_record': [],
        'repeat_support': ['other'], 'repeat_recover': ['other'],
        'repeat_closure': ['forall','other','Contact.Reproduce'],
        'repeat_growth': ['forall','other','Not','Contact.Reproduce','Exists'],
        'repeat_free': [joint+'rax_solution'],
        'repeat_strict': [joint+'rax_solution','other'],
        'repeat_partition': [joint+'rax_solution','other'],
    }.items():
        actual = [t for _,p,t,_ in props[ns+name] if p]
        require(actual == expected, 'unexpected proposition input '+name+' '+repr(actual))
    require(not any(n.startswith('Concise.') for n in checks['primitive']), 'geometry in primitive')
    for label in ('square','growth'):
        reach = checks[label]
        banned = {joint+n for n in ('rw_marked','rax_solution','hs_frame_base','rr_root','ro_proper')}
        banned.update({'Concise.ContactInput.datum','Concise.ContactInput.rows'})
        require(not reach & banned, 'geometric dependency in '+label)
        require('Contact.Reproduce' in reach, 'missing raw reproduction in '+label)
    require('Nat' not in checks['square'], 'counter used in raw square proof')
    require(ns+'calibration_model' in checks['existence'], 'missing constructed model')
    require(ns+'calibration_model' not in checks['nine'] and
            not any(n.startswith(ns+'Nine.') for n in checks['existence']), 'dependent examples')
    require({ns+'repeat_closure',joint+'hs_frame_base'} <= checks['support'], 'missing support')
    require({ns+'repeat_unordered','Contact.Echo'} <= checks['unordered'], 'missing independent orders')
    require({ns+'repeat_two',ns+'repeat_branch'} <= checks['doubling'], 'missing branches')
    require({ns+'repeat_nine_stop', ns+'repeat_nine_raw', ns+'repeat_nine_reject'} <= checks['nine'],
            'missing nine-point tests')
    lines = ['module\tkind\tname\tfirst_use\tproposition_inputs\tlocal_dependencies']
    for n,(m,k) in sorted(named.items()):
        full = full_name(ns,n)
        require(full in model, 'unreachable declaration '+n)
        require(data[full][0]==k, 'kind mismatch '+n)
        scope = next((key for key in checks if full in checks[key]),'model')
        args = [var+'='+head for var,p,head,_ in props.get(full,[]) if p]
        local = sorted(key for key in named if full_name(ns,key) in data[full][2])
        lines.append('\t'.join([m,k,n,scope,','.join(args) or '-',','.join(local) or '-']))
    totals = dict(checkpoint=verify.BASE, modules=len(REPEAT), reachable=len(model),
                  definitions=sum(k == 'definition' for _,k in named.values()),
                  inductives=sum(k == 'inductive' for _,k in named.values()),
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
    parser.add_argument('--refresh', action='store_true', help='replay and replace the reproduction ledger')
    args = parser.parse_args()
    require(not (args.refresh and args.inventory), 'select one mode')
    base = verify.foundation()
    frame_data()
    import replay
    modules, named = sources(base)
    ns = replay.NS
    raw = gzip.decompress((OUT/'kernel.json.gz').read_bytes()) if args.inventory else run(base,modules,ns)
    reports = report(raw,ns,modules,named)
    if args.refresh:
        OUT.mkdir(parents=True, exist_ok=True)
        (OUT/'kernel.json.gz').write_bytes(gzip.compress(raw,mtime=0))
        for name,content in reports.items():
            (OUT/name).write_bytes(content)
    for name,content in reports.items():
        require((OUT/name).read_bytes() == content, 'changed reproduction ledger '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes()) == raw, 'kernel ledger mismatch')
    print('Verified all',len(named),'new declarations. Replayed both examples and checked the hypothesis inventory.')
    if args.inventory:
        print('Saved results checked. No Lean process started.')


if __name__ == '__main__':
    main()

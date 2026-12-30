"""Replay the nine-point test and its positive comparison in an empty kernel."""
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

OUT = ROOT/'verification'/'nine'
NINE = tuple('RHNine'+name for name in """
Base Table Read Algebra Pairing Cubic Return Motion Signs Unit Closure
""".split())
PROFILES = {
    'return': ['nine_exact'],
    'motion': ['nine_turn', 'nine_labels', 'nine_frame_unit', 'nine_kernel'],
    'axis': ['nine_no_axis', 'nine_no_scalar_turn'],
    'exclusion': ['nine_no_datum', 'nine_no_access'],
    'converse': ['nine_converse_fails'],
    'combined': ['nine_counterexample'],
}
CLOSED = ('nine_counterexample', 'nine_converse_fails', 'nine_turn')


def sources(base):
    old = [*verify.LOCAL, *ZONAL, *FRAME, *CAL]
    order = [*base.CHAPTERS, *old, *NINE]
    require({f.stem for f in ROOT.glob('RHNine*.lean')} == set(NINE), 'unexpected sources')
    named, need = {}, {'RHNineClosure'}
    for m in reversed([*old, *NINE]):
        if m not in need:
            continue
        src = (ROOT/(m+'.lean')).read_text()
        imports = re.findall(r'^import ([\w.]+)$', src, re.M)
        require(all(d == 'Init' or d in order[:order.index(m)] for d in imports), 'import in '+m)
        need.update(imports)
        if m not in NINE:
            continue
        decls = re.findall(r'^(def|inductive|abbrev|theorem) (\w+)', src, re.M)
        require([n for _, n in decls] == re.findall(r'^#print axioms (\w+)$', src, re.M),
                'missing axiom listing in '+m)
        for kind, n in decls:
            require(n not in named, 'duplicate '+n)
            named[n] = [m, 'definition' if kind in ('abbrev','def') else kind]
    require(set(NINE) <= need, 'unreachable module')
    return [m for m in old if m in need] + list(NINE), named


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
        driver = 'import RHNineClosure\n' + audit
        for name in ['roots', 'groups', 'audit.json']:
            require(driver.count('"'+name+'"') == 1, 'unexpected driver')
            driver = driver.replace('"'+name+'"', '"nine-'+name+'"')
        (base.BUILD/'NineCheck.lean').write_text(driver)
        write = ns.removesuffix('RH.Nine.')+'hs_member_write'
        roots = [ns+n for n in CLOSED] + [ns.removesuffix('Nine.')+'calibration_model', write]
        (base.BUILD/'nine-roots').write_text('\n'.join(roots))
        (base.BUILD/'nine-groups').write_text('\n'.join(
            ' '.join([label]+[ns+n for n in roots]) for label,roots in PROFILES.items()))
        cmd = base.guard.command(str(base.LEAN), [*base.FLAGS, '-R', '.', 'NineCheck.lean'])
        require(base.guard.supervise(cmd, fd) == 0, 'nine replay failed')
        return (base.BUILD/'nine-audit.json').read_bytes()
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
    model = set.union(*(closure(n) for n in CLOSED))
    checks = {key:set.union(*(closure(n) for n in names)) for key,names in PROFILES.items()}
    require(set(checks) == {key for key,*_ in groups}, 'missing replay group')
    for key,total,proofs,_ in groups:
        reach = checks[key]
        require(reach <= model, 'disconnected profile '+key)
        require(len(reach) <= total and len(set(props) & reach) == proofs, 'wrong group '+key)
    rh = ns.removesuffix('Nine.')
    joint = rh.removesuffix('RH.')
    positive = rh+'calibration_model'
    require(positive in props and positive not in model, 'missing independent positive comparison')
    for root in [positive, *(ns+n for names in PROFILES.values() for n in names)]:
        # nine_labels states the universal motion law directly. Its
        # three local antecedents are the motion pair and its two edges.
        expected = [joint+'pmv_pair', 'other', 'other'] if root == ns+'nine_labels' else []
        require([t for _,p,t,_ in props[root] if p] == expected, 'unexpected proposition input '+root)
    for n in ('nine_exact', 'nine_labels', 'nine_frame_unit', 'nine_kernel', 'nine_no_axis'):
        reach = closure(n)
        banned = {joint+'rw_at', joint+'rw_marked', joint+'rax_solution',
                  'Concise.ContactInput.datum', 'Concise.ContactInput.rows', rh+'FrameAccess'}
        require(not reach & banned, 'geometric dependency in '+n)
        require(not any(k.startswith(('Concise.TransverseLab.', 'Concise.ThreeField.')) or
                        k.startswith(rh+'calibration_') for k in reach), 'prior proof used in '+n)
    calc = checks['return']
    for key in ('RecoverFirst','RecoverSecond','CalValue','CalMul','CalAdd'):
        require(rh+key in calc, 'missing actual recovery operation '+key)
    require('Contact.Agree' in calc, 'missing directional comparison')
    require(ns+'nine_add' in checks['exclusion'] and ns+'no_three' in checks['exclusion'],
            'missing additive obstruction')
    require(rh+'FrameUnit' in checks['motion'] and ns+'nine_signs' in checks['motion'],
            'missing unit test')
    lines = ['module\tkind\tname\tfirst_use\tproposition_inputs\tlocal_dependencies']
    for n,(m,k) in sorted(named.items()):
        full = ns+n
        require(full in model, 'unreachable declaration '+n)
        require(data[full][0]==k, 'kind mismatch '+n)
        scope = next((key for key in checks if full in checks[key]),'model')
        args = [var+'='+head for var,p,head,_ in props.get(full,[]) if p]
        local = sorted(d[len(ns):] for d in data[full][2] if d.startswith(ns) and d[len(ns):] in named)
        lines.append('\t'.join([m,k,n,scope,','.join(args) or '-',','.join(local) or '-']))
    totals = dict(checkpoint=verify.BASE, modules=len(NINE), counterexample_dependencies=len(model),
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
    parser.add_argument('--refresh', action='store_true', help='replay and replace the nine ledger')
    args = parser.parse_args()
    require(not (args.refresh and args.inventory), 'select one mode')
    base = verify.foundation()
    frame_data()
    import replay
    modules, named = sources(base)
    ns = replay.NS+'Nine.'
    raw = gzip.decompress((OUT/'kernel.json.gz').read_bytes()) if args.inventory else run(base,modules,ns)
    reports = report(raw,ns,modules,named)
    if args.refresh:
        OUT.mkdir(parents=True, exist_ok=True)
        (OUT/'kernel.json.gz').write_bytes(gzip.compress(raw,mtime=0))
        for name,content in reports.items():
            (OUT/name).write_bytes(content)
    for name,content in reports.items():
        require((OUT/name).read_bytes() == content, 'changed nine ledger '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes()) == raw, 'kernel ledger mismatch')
    print('Verified all',len(named),'new declarations. The positive comparison and the nine-point test are independent closed proofs.')
    if args.inventory:
        print('Saved results checked. No Lean process started.')


if __name__ == '__main__':
    main()

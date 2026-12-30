"""Check recovery from directional agreement, including the one-table computations."""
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

OUT = ROOT/'verification'/'calibration'
CAL = tuple('RHCalibration'+name for name in """
Faces Algebra Direction Move Pairing Tables Transfer Return Fibre Precision Closure
""".split())
PROFILES = {
    'computations': ['RecoverFirst','RecoverSecond'],
    'pairing': ['calibration_value'],
    'rows': ['calibration_rows'],
    'record': ['calibration_record'],
    'datum': ['calibration_from_datum'],
}
CLOSED = 'calibration_model'


def sources(base):
    old = [*verify.LOCAL, *ZONAL, *FRAME]
    order = [*base.CHAPTERS, *old, *CAL]
    require({f.stem for f in ROOT.glob('RHCalibration*.lean')} == set(CAL), 'unexpected sources')
    named, need = {}, {'RHCalibrationClosure'}
    for m in reversed([*old, *CAL]):
        if m not in need:
            continue
        src = (ROOT/(m+'.lean')).read_text()
        imports = re.findall(r'^import ([\w.]+)$', src, re.M)
        require(all(d == 'Init' or d in order[:order.index(m)] for d in imports), 'import in '+m)
        need.update(imports)
        if m not in CAL:
            continue
        decls = re.findall(r'^(def|theorem) (\w+)', src, re.M)
        require([n for _, n in decls] == re.findall(r'^#print axioms (\w+)$', src, re.M),
                'missing axiom listing in '+m)
        for kind, n in decls:
            require(n not in named, 'duplicate '+n)
            named[n] = [m, 'definition' if kind == 'def' else kind]
    require(set(CAL) <= need, 'unreachable module')
    return [m for m in old if m in need] + list(CAL), named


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
        driver = 'import RHCalibrationClosure\n' + audit
        for name in ['roots', 'groups', 'audit.json']:
            require(driver.count('"'+name+'"') == 1, 'unexpected driver')
            driver = driver.replace('"'+name+'"', '"calibration-'+name+'"')
        (base.BUILD/'CalCheck.lean').write_text(driver)
        write = ns.removesuffix('RH.')+'hs_member_write'
        (base.BUILD/'calibration-roots').write_text(ns+CLOSED+'\n'+write)
        (base.BUILD/'calibration-groups').write_text('\n'.join(
            ' '.join([label]+[ns+n for n in roots]) for label,roots in PROFILES.items()))
        cmd = base.guard.command(str(base.LEAN), [*base.FLAGS, '-R', '.', 'CalCheck.lean'])
        require(base.guard.supervise(cmd, fd) == 0, 'calibration replay failed')
        return (base.BUILD/'calibration-audit.json').read_bytes()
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
    model = closure(CLOSED)
    checks = {key:set.union(*(closure(n) for n in names)) for key,names in PROFILES.items()}
    require(set(checks) == {key for key,*_ in groups}, 'missing replay group')
    for key,total,proofs,_ in groups:
        reach = checks[key]
        require(reach <= model, 'disconnected profile '+key)
        require(len(reach) <= total and len(set(props) & reach) == proofs, 'wrong group '+key)
    joint = ns.removesuffix('RH.')
    inputs = {'calibration_rows':['Concise.ContactInput.rows'],
              'calibration_from_datum':['Concise.ContactInput.datum'],
              'calibration_record':[joint+'rax_solution'],
              'calibration_value':[joint+'rw_marked'],
              'calibration_datum':[], 'calibration_alias':['Contact.A','Contact.Row'],
              CLOSED:[]}
    for n,heads in inputs.items():
        got = [t for _,p,t,_ in props[ns+n] if p]
        require(got == heads, 'unexpected premises for '+n+' '+repr(got))
    for n in checks['datum']:
        require(n.split('.')[0] not in ('Nat','Int','Float','Real','Complex'), 'external scalar '+n)
        require(not n.startswith(('Concise.TransverseLab.', 'Concise.ThreeField.')), 'model in proof')
    # Check definition bodies as well as public types. Only the two public
    # contact predicates and the elementary table interfaces connect these
    # computations to the pre-existing geometry.
    allowed = {'Row','A','Agree','ConstantRow','KernelEdges','Links','hs_unit'}
    calc = checks['computations']
    for n in calc:
        short = n.split('.')[-1]
        if n.startswith(('Concise.', 'Contact.')):
            require(short in allowed or (n == ns+short and short in named and
                    named[short][1]=='definition'), 'hidden dependency '+n)
    require('Contact.Agree' in calc and ns+'CalAxis' in calc and ns+'CalValue' in calc,
            'missing directional input')
    for root in ('CalAxis','CalAdd','CalMul','CalValue','CalFirst','CalSecond'):
        require(not any(k.startswith(('Contact.',joint)) and not k.startswith(ns) for k in closure(root)),
                'hidden geometric input '+root)
    lines = ['module\tkind\tname\tfirst_use\tproposition_inputs\tlocal_dependencies']
    for n,(m,k) in sorted(named.items()):
        full = ns+n
        require(full in model, 'unreachable declaration '+n)
        require(data[full][0]==k, 'kind mismatch '+n)
        scope = next((key for key in checks if full in checks[key]),'model')
        args = [var+'='+head for var,p,head,_ in props.get(full,[]) if p]
        local = sorted(d[len(ns):] for d in data[full][2] if d.startswith(ns) and d[len(ns):] in named)
        lines.append('\t'.join([m,k,n,scope,','.join(args) or '-',','.join(local) or '-']))
    totals = dict(checkpoint=verify.BASE, modules=len(CAL), computation_dependencies=sorted(calc),
                  definitions=len(named) -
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
    parser.add_argument('--refresh', action='store_true', help='replay and replace the calibration ledger')
    args = parser.parse_args()
    require(not (args.refresh and args.inventory), 'select one mode')
    base = verify.foundation()
    frame_data()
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
        require((OUT/name).read_bytes() == content, 'changed calibration ledger '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes()) == raw, 'kernel ledger mismatch')
    print('Verified all',len(named),'new declarations. The model has no premises. The geometric conditions are listed separately.')
    if args.inventory:
        print('Saved results checked. No Lean process started.')


if __name__ == '__main__':
    main()

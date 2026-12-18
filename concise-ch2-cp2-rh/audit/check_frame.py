"""Replay the local contact tests, exact unit comparison and two independence witnesses."""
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

from check_zonal import ZONAL

OUT = ROOT / 'verification' / 'frame'
FRAME = ('Directions',) + tuple('RHFrame' + x for x in """
Local Shift Origin Evidence Probe Seed Unit HistoryLink Rebuild Read Growth Distinction Faithful Reading Direction Obstruction Closure
""".split())
NATIVE = 'frame_seed_iff'
FORWARD = 'frame_seed_return'
CLOSED = 'frame_seed_model'
OMISSIONS = ['frame_missing_unit', 'frame_missing_access']
READINGS = ['two_directions', 'directions_after']
FRONT = ['Row', 'A', 'Agree', 'whole']


def frame_data(stage=None):
    names = (ROOT/'audit/frame.names').read_bytes()
    raw = gzip.decompress((ROOT/'audit/frame.gz').read_bytes())
    require(hashlib.sha256(raw).hexdigest() ==
            '26e0cd90cfff3ed3ebcfc8f9533a48d7ceebaeb055113331079f5adc927f4430', 'changed frame proofs')
    require(hashlib.sha256(names).hexdigest() ==
            '3a03eb2cded600967ad55888a67964e207b41ad49e7df40e73a8753ce9261984', 'changed frame inventory')
    require(len(set(names.decode().splitlines())) == 3788, 'bad frame inventory')
    if stage:
        (stage/'frame').write_bytes(raw)
        (stage/'frame.names').write_bytes(names)


def sources(base):
    old = list(base.CHAPTERS) + list(verify.LOCAL) + list(ZONAL)
    order = old + list(FRAME)
    require({f.stem for f in ROOT.glob('RHFrame*.lean')} - set(verify.LOCAL) == set(FRAME) - {'Directions'},
            'unexpected frame source list')
    named, need = {}, {'RHFrameObstruction', 'RHFrameClosure', 'RHFrameDirection'}
    for m in reversed(order[len(base.CHAPTERS):]):
        if m not in need:
            continue
        src = (ROOT / (m+'.lean')).read_text()
        imports = re.findall(r'^import ([\w.]+)$', src, re.M)
        require(all(d == 'Init' or d in order[:order.index(m)] for d in imports), 'bad import in ' + m)
        need.update(imports)
        if m not in FRAME:
            continue
        decls = re.findall(r'^(def|theorem) (\w+)', src, re.M)
        if m == 'Directions':
            require(imports == ['Init'] and '#print' not in src, 'unexpected dependency in opening')
            listed = FRONT
        else:
            listed = re.findall(r'^#print axioms (\w+)$', src, re.M)
        require([n for _, n in decls] == listed, 'incomplete axiom listing in ' + m)
        for kind, n in decls:
            require(n not in named, 'duplicate name ' + n)
            named[n] = [m, 'definition' if kind == 'def' else kind]
    require(set(FRAME) <= need, 'unreachable module')
    return [m for m in (*verify.LOCAL, *ZONAL) if m in need] + list(FRAME), named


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
        driver = 'import RHFrameClosure\nimport RHFrameObstruction\n' + audit
        driver += ''.join('\n#print axioms Contact.'+n+'\n' for n in FRONT)
        for name in ['roots', 'groups', 'audit.json']:
            require(driver.count('"'+name+'"') == 1, 'unexpected driver')
            driver = driver.replace('"'+name+'"', '"frame-'+name+'"')
        (base.BUILD/'FrameCheck.lean').write_text(driver)
        write = ns.removesuffix('RH.') + 'hs_member_write'
        (base.BUILD/'frame-roots').write_text('\n'.join([ns+CLOSED, *[ns+n for n in OMISSIONS+READINGS], write]))
        (base.BUILD/'frame-groups').write_text('native '+ns+NATIVE+'\nforward '+ns+FORWARD+
            '\nwhole Contact.whole\nreadings '+' '.join(ns+n for n in READINGS))
        cmd = base.guard.command(str(base.LEAN), [*base.FLAGS, '-R', '.', 'FrameCheck.lean'])
        require(base.guard.supervise(cmd, fd) == 0, 'frame replay failed')
        return (base.BUILD/'frame-audit.json').read_bytes()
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
    native, forward, model = map(closure, (NATIVE, FORWARD, CLOSED))
    omissions = set.union(*(closure(k) for k in OMISSIONS))
    require(native <= forward <= model, 'broken order of proof dependencies')
    readings = set.union(*(closure(k) for k in READINGS))
    whole = closure('Contact.whole')
    require(whole <= readings, 'unused directions')
    require(not any(n.startswith('Concise.') for n in whole), 'contact theorem requires old package')
    require(not any(p for _, p, _, _ in props['Contact.whole']), 'whole has a hypothesis')
    for root in READINGS:
        require([head for _,p,head,_ in props[ns+root] if p] == ['Concise.ContactInput.datum'],
                'unexpected directional hypothesis')
    check = dict(native=native, forward=forward, readings=readings, whole=whole)
    require({k for k, *_ in groups} == set(check), 'missing replay group')
    for key, total, proofs, _ in groups:
        reach = check[key]
        require(len(reach) <= total and len(set(props) & reach) == proofs, 'wrong group ' + key)
    seed = closure('FrameSeed')
    banned = {'datum','sgl_frame','sgl_row','ent_same','ent_kernel','hs_rebuild','rw_marked',
              'rax_solution','ZonalObject','FrameUnit','am_mul','hs_shared','ac_compact','ac_partner'}
    require(not any(k.split('.')[-1] in banned for k in seed), 'recovery included in seed')
    for n in forward | readings:
        require(n.split('.')[0] not in ('Nat','Int','Float','Real','Complex'), 'external scalar ' + n)
        require(not n.startswith(('Concise.TransverseLab.', 'Concise.ThreeField.')), 'model used in proof')
    joint = ns.removesuffix('RH.')
    for n in ('hs_exact_four_parameters','hs_exact_equations','hs_rebuild_select','hs_group_duality'):
        require(joint+n in forward, 'missing upstream result ' + n)
    for root in (NATIVE, FORWARD, CLOSED, *OMISSIONS):
        hyp = [head for _,p,head,_ in props[ns+root] if p]
        require(hyp == ([ns+'FrameSeed'] if root == FORWARD else []),
                'unexpected hypotheses in '+root+' '+repr(hyp))
    lines = ['module\tkind\tname\tfirst_use\tproposition_inputs\tlocal_dependencies']
    def fullname(n):
        if named[n][0] == 'Directions':
            return 'Contact.'+n
        return ('Concise.TransverseLab.Three.' if n.startswith('frame_read_') else ns) + n
    local_names = {fullname(n): n for n in named}
    for n,(m,k) in sorted(named.items()):
        full = fullname(n)
        require(full in model or full in omissions or full in readings, 'unreachable declaration ' + n)
        require(data[full][0] == k, 'kind mismatch ' + n)
        scope = ('native' if full in native else 'forward' if full in forward else
                 'whole' if full in whole else 'readings' if full in readings else
                 'model' if full in model else 'omission')
        inputs = [var+'='+head for var,p,head,_ in props.get(full,[]) if p]
        local = sorted(local_names[d] for d in data[full][2] if d in local_names)
        lines.append('\t'.join([m,k,n,scope,','.join(inputs) or '-',','.join(local) or '-']))
    totals = dict(checkpoint=verify.BASE, modules=len(FRAME), seed_dependencies=sorted(seed),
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
    parser.add_argument('--refresh', action='store_true', help='replay and replace the frame ledger')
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
        require((OUT/name).read_bytes() == content, 'changed frame ledger '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes()) == raw, 'kernel ledger mismatch')
    print('Verified all',len(named),'new declarations. The model and both omission tests have no premises.')
    if args.inventory:
        print('Saved results checked. No Lean process started.')


if __name__ == '__main__':
    main()

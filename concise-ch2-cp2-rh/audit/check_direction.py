"""Replay the relational and table approaches to the geometric frame in an empty kernel."""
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

from check_repeat import REPEAT

OUT = ROOT/'verification'/'direction'
DIRECTION = tuple('RHContact'+name for name in """
Blank Motion Cell Radial Rigid Inverse Slide Unit Reading Pole Column Output
Criterion Corner Forward Reverse Seed Directions Unique Arithmetic Closure
""".split())
PROFILES = {
    'directional_inputs': ['DirectionTests'],
    'motion': ['contact_perp'],
    'predecessor': ['contact_predecessor'],
    'reverse': ['contact_reverse'],
    'frame': ['contact_frame'],
    'unique': ['contact_unique'],
    'step': ['ByStep'],
    'chart': ['contact_chart'],
    'arithmetic': ['contact_add','contact_multiply'],
    'corner': ['contact_opposite'],
    'inverse': ['contact_inverse'],
    'table_inputs': ['ContactTests'],
    'blank': ['contact_blank'],
    'column': ['contact_project'],
    'change': ['contact_slide', 'contact_cell'],
    'directions': ['contact_direction_iff'],
    'table': ['contact_criterion', 'contact_link_iff'],
    'literal': ['contact_literal'],
    'record': ['contact_record'],
    'existence': ['contact_model'],
}
ROOTS = ('contact_model','contact_link_iff')


def sources(base):
    old = [*verify.LOCAL, *ZONAL, *FRAME, *CAL, *NINE, *REPEAT]
    order = [*base.CHAPTERS, *old, *DIRECTION]
    require({f.stem for f in ROOT.glob('RHContact*.lean')} - set(verify.LOCAL) == set(DIRECTION), 'unexpected sources')
    named, need = {}, {'RHContactClosure'}
    for m in reversed([*old, *DIRECTION]):
        if m not in need:
            continue
        src = (ROOT/(m+'.lean')).read_text()
        imports = re.findall(r'^import ([\w.]+)$', src, re.M)
        require(all(d == 'Init' or d in order[:order.index(m)] for d in imports), 'import in '+m)
        need.update(imports)
        if m not in DIRECTION:
            continue
        decls = re.findall(r'^(def|inductive|abbrev|theorem) (\w+)', src, re.M)
        require([n for _, n in decls] == re.findall(r'^#print axioms (\w+)$', src, re.M),
                'missing axiom listing in '+m)
        for kind, n in decls:
            require(n not in named, 'duplicate '+n)
            named[n] = [m, 'definition' if kind in ('abbrev','def') else kind]
    require(set(DIRECTION) <= need, 'unreachable module')
    return [m for m in old if m in need] + list(DIRECTION), named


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
        driver = 'import RHContactClosure\n' + audit
        for name in ['roots', 'groups', 'audit.json']:
            require(driver.count('"'+name+'"') == 1, 'unexpected driver')
            driver = driver.replace('"'+name+'"', '"direction-'+name+'"')
        (base.BUILD/'DirectionCheck.lean').write_text(driver)
        write = ns.removesuffix('RH.')+'hs_member_write'
        roots = [ns+n for n in ROOTS] + [write]
        (base.BUILD/'direction-roots').write_text('\n'.join(roots))
        (base.BUILD/'direction-groups').write_text('\n'.join(
            ' '.join([label]+[ns+n for n in roots]) for label,roots in PROFILES.items()))
        cmd = base.guard.command(str(base.LEAN), [*base.FLAGS, '-R', '.', 'DirectionCheck.lean'])
        require(base.guard.supervise(cmd, fd) == 0, 'direction replay failed')
        return (base.BUILD/'direction-audit.json').read_bytes()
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
        'contact_model': [], 'contact_direction_iff': [], 'contact_criterion': [],
        'contact_link_iff': [], 'contact_literal': [],
        'contact_frame': [ns+'DirectionTests'], 'contact_record': [ns+'DirectionTests'],
        'contact_from_tests': [ns+'ContactTests'], 'contact_tests': [joint+'rax_solution'],
        'contact_directions': [joint+'rax_solution','other'],
    }.items():
        actual = [t for _,p,t,_ in props[ns+name] if p]
        require(actual == expected, 'unexpected proposition input '+name+' '+repr(actual))

    def short(reach):
        return {n.split('.')[-1] for n in reach}

    geometric = {'rw_marked','rax_solution','datum','rows','hs_response_exists'}
    scalar = {'IntrinsicSum','ProbeSum','am_mul','ap_value','ac_compact','ac_partner',
              'rgc_eval','rgc_partner','CalFirst','CalSecond','RecoverFirst','RecoverSecond'}
    for label in ('directional_inputs','motion','predecessor','reverse','frame','step','unique','corner',
                  'inverse','table_inputs','blank','column','change'):
        reach = short(checks[label])
        require(not reach & geometric, 'geometric dependency in '+label+repr(reach & geometric))
        if label in ('directional_inputs','motion','predecessor','reverse','frame','step','unique'):
            require(not reach & scalar, 'scalar dependency in '+label+repr(reach & scalar))
            require(not any(n.startswith(ns+'Cal') for n in checks[label]), 'evaluator in '+label)
    for label in ('chart','arithmetic'):
        late = {'rax_solution','ac_compact','ac_partner','CalFirst','CalSecond','RecoverFirst',
                'RecoverSecond','hs_exact_equations','rd_height','hs_response_exists','datum'}
        require(not short(checks[label]) & late, 'late dependency in '+label+repr(short(checks[label]) & late))
        require(ns+'contact_frame' in checks[label], 'missing direct frame construction')
    require({'contact_unique','contact_translate','contact_chart'} <= short(checks['arithmetic']),
            'no comparison between the steps and addition')
    require(not short(checks['directional_inputs']) &
            {'Slide','hs_frame_base','hs_frame_input','hs_perp_motion','Bridge','sc_pair'},
            'old witnesses in directional test')
    require({'contact_predecessor','contact_reverse','contact_empty','contact_place',
             'contact_cover','repeat_closure'} <= short(checks['frame']), 'missing frame proof')
    require({'contact_blank','contact_project','contact_inverse','contact_cell',
             'contact_identify'} <= short(checks['table']), 'missing evaluation proof')
    require('hs_response_exists' in short(checks['existence']), 'missing constructed instance')
    for key in ('directions','table','record','literal'):
        require('hs_response_exists' not in short(checks[key]), 'example used by '+key)
    require({'contact_opposite','hs_exact_equations','repeat_record','contact_add','contact_multiply'} <= short(checks['record']),
            'missing recorded conclusion')
    lines = ['module\tkind\tname\tfirst_use\tproposition_inputs\tlocal_dependencies']
    for n,(m,k) in sorted(named.items()):
        full = ns+n
        require(full in model, 'unreachable declaration '+n)
        require(data[full][0]==k, 'kind mismatch '+n)
        scope = next((key for key in checks if full in checks[key]),'model')
        args = [var+'='+head for var,p,head,_ in props.get(full,[]) if p]
        local = sorted(key for key in named if ns+key in data[full][2])
        lines.append('\t'.join([m,k,n,scope,','.join(args) or '-',','.join(local) or '-']))
    totals = dict(checkpoint=verify.BASE, modules=len(DIRECTION), reachable=len(model),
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
    parser.add_argument('--refresh', action='store_true', help='replay and replace the directional ledger')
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
        require((OUT/name).read_bytes() == content, 'changed directional ledger '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes()) == raw, 'kernel ledger mismatch')
    print('Verified all',len(named),'new declarations. Checked the two routes and the hypothesis inventory.')
    if args.inventory:
        print('Saved results checked. No Lean process started.')


if __name__ == '__main__':
    main()

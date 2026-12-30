"""Check point recovery, availability, cyclicity and the projection criterion."""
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

from check_direction import DIRECTION

from check_reading import READING

from check_early import EARLY

from check_local import LOCAL

OUT = ROOT/'verification'/'self'
SELF = tuple('RHSelf'+name for name in """
Return Direction Corner Motion Crossing Recovery Criterion Reflection Projection Four Closure
""".split())
PROFILES = {
    'point': ['self_point_iff', 'self_direction_iff', 'self_contact_iff', 'self_identify'],
    'availability': ['self_return_iff', 'self_decide'],
    'full': ['self_full'],
    'motion': ['self_motion','self_inclusion','self_fibre'],
    'witness': ['self_distinguish','self_cross'],
    'separation': ['self_separate'],
    'cycle': ['self_cycle'],
    'recovery': ['self_recover'],
    'equivalence': ['self_criterion','self_restored'],
    'projection': ['self_projection_iff'],
    'record': ['self_record_iff'],
    'existence': ['self_exists'],
    'comparison': ['self_lost_contact'],
    'four':['self_four_boundary','self_four_conflict'],
}
ROOTS = tuple(dict.fromkeys(n for group in PROFILES.values() for n in group))


def sources(base):
    old = [*verify.LOCAL, *ZONAL, *FRAME, *CAL, *NINE, *REPEAT, *DIRECTION, *READING, *EARLY, *LOCAL]
    order = [*base.CHAPTERS, *old, *SELF]
    require({f.stem for f in ROOT.glob('RHSelf*.lean')} - set(verify.LOCAL) == set(SELF), 'unexpected sources')
    named, need = {}, {'RHSelfClosure'}
    for m in reversed([*old, *SELF]):
        if m not in need:
            continue
        src = (ROOT/(m+'.lean')).read_text()
        imports = re.findall(r'^import ([\w.]+)$', src, re.M)
        require(all(d == 'Init' or d in order[:order.index(m)] for d in imports), 'import in '+m)
        need.update(imports)
        if m not in SELF:
            continue
        decls = re.findall(r'^(?:noncomputable )?(def|inductive|abbrev|theorem) (\w+)', src, re.M)
        require([n for _, n in decls] == re.findall(r'^#print axioms (\w+)$', src, re.M),
                'missing axiom listing in '+m)
        for kind, n in decls:
            require(kind == 'theorem', 'new input definition in '+m)
            require(n not in named, 'duplicate '+n)
            named[n] = [m, kind]
    require(set(SELF) <= need, 'unreachable module')
    return [m for m in old if m in need] + list(SELF), named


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
        driver = 'import RHSelfClosure\nimport Response\n' + audit
        # The shorter forward route does not need the old full history.
        # Replay that control separately and also corrupt the new proof.
        start = driver.index('  let some (.thmInfo original) := input[')
        end = driver.index('  let count ← record input checked', start)
        old = driver[start:end]
        require(old.count('Joint.hs_response_exists') == 1, 'unexpected control')
        new = old.replace('Joint.hs_response_exists','Joint.RH.self_exists').replace(
            'ModularAudit.invalid','ModularAudit.invalidProjection').replace(
            'Corrupted existence proof rejected','Corrupted projection proof rejected')
        driver = driver[:end] + new + driver[end:]
        for name in ['roots', 'groups', 'audit.json']:
            require(driver.count('"'+name+'"') == 1, 'unexpected driver')
            driver = driver.replace('"'+name+'"', '"self-'+name+'"')
        (base.BUILD/'SelfCheck.lean').write_text(driver)
        write = ns.removesuffix('RH.')+'hs_member_write'
        reference = ns.removesuffix('RH.')+'hs_response_exists'
        roots = [ns+n for n in ROOTS] + [write,reference]
        (base.BUILD/'self-roots').write_text('\n'.join(roots))
        (base.BUILD/'self-groups').write_text('\n'.join(
            ' '.join([label]+[ns+n for n in roots]) for label,roots in PROFILES.items()))
        cmd = base.guard.command(str(base.LEAN), [*base.FLAGS, '-R', '.', 'SelfCheck.lean'])
        require(base.guard.supervise(cmd, fd) == 0, 'local replay failed')
        return (base.BUILD/'self-audit.json').read_bytes()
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
    # Inspect the actual theorem types in addition to replaying the proofs.
    base = 'sym loop whole rot fe'
    expected = {
        'self_point_iff':'zero','self_direction_iff':'back blank','self_contact_iff':'',
        'self_identify':'sym equal','self_total':'sym loop equal','self_return_iff':'',
        'self_decide':'sym loop whole','self_full':'sym loop run off back',
        'self_motion':base+' zero test point',
        'self_compatibility':base+' both move a a a a a',
        'self_cross':base+' zero point witness a a',
        'self_dichotomy':'w','self_witness':'w','self_point':'h',
        'self_distinguish':base+' zero point ft live',
        'self_stationary':'sym loop whole fixed miss',
        'self_fibre':base+' zero test point a',
        'self_hidden':base+' zero test de df ex fx',
        'self_reflected_axis':'','self_reflected_read':'','self_reflected_back':'',
        'self_split_witness':'',
        'self_four_project':'','self_four_back':'','self_four_boundary':'','self_four_conflict':'',
        'self_corner':base+' zero test fixed de df',
        'self_inclusion':'sym loop whole move xe incl',
        'self_separate':base+' zero test point witness',
        'self_cycle':'equal point witness rot fe test',
        'self_recover':'h','self_criterion':'','self_restored':'h',
        'self_project':'h','self_projection_iff':'rest','self_record_iff':'rest',
        'self_record':'s loop','self_exists':'','self_split_boundary':'','self_lost_contact':'',
    }
    require(set(expected) == set(named), 'missing binder check')
    for name,names in expected.items():
        actual = [v for v,p,_,_ in props[ns+name] if p]
        require(actual == names.split(), 'unexpected premises '+name+' '+repr(actual))
    def short(label):
        return {n.split('.')[-1] for n in checks[label]}
    late = {'rax_solution','rw_marked','hs_frame_restore','hs_frame_supply','hs_rebuild',
            'contact_chart','raw_diagonal','contact_direction_iff','hs_shared','hs_member',
            'datum','local_solution','early_solution','ap_value','rs_turns','CalFirst','CalSecond'}
    for label,reach in checks.items():
        names = short(label)
        if label not in ('comparison','existence','four'):
            require(not any('.Split.' in n or '.FieldModel.' in n or '.ClaudeModel.' in n
                            for n in reach), 'concrete model in '+label)
        if label in ('point','availability','full','motion','witness','separation','cycle','recovery'):
            require(not names & late, 'late premise in '+label+' '+repr(names & late))
            if label != 'recovery':
                require('DirectionTests' not in names, 'later tests in '+label)
        if label in ('motion','witness','separation'):
            require(not names & {'early_cycle','early_orbit','local_reconstruct','local_short_fibre',
                    'local_rank_iff','local_pin_fibre','local_comparison'},'cycle used in '+label)
        if label in ('point','availability','full'):
            require(not names & {'LocalStep','hs_perp_motion','ContactTransport','Slide'},
                    'transversal used in '+label)
        if label == 'point':
            require(not names & {'RawRead','WholeReading','Paired'}, 'late reading in point test')
    for label,required in {
        'availability':'self_total raw_axis_total raw_reproduce',
        'motion':'self_corner self_stationary short_reports self_decide self_motion',
        'witness':'self_distinguish short_move',
        'separation':'self_cross self_fibre local_separate local_total_iff local_axial',
        'cycle':'self_separate early_diag_silent early_cycle self_return_iff',
        'recovery':'self_cycle early_recover',
        'equivalence':'self_recover self_dichotomy self_point self_compatibility',
        'projection':'self_contact_iff self_identify self_criterion self_project',
        'record':'self_record self_projection_iff local_kernels hs_member_rule hs_member_read',
        'existence':'self_record hs_direct_entry hs_exact_decode',
        'comparison':'self_split_boundary self_reflected_back self_compatibility isotropic',
        'four':'self_four_project self_four_back self_recover two_outputs no_frame projection_or_common',
    }.items():
        missing = set(required.split()) - short(label)
        require(not missing, 'missing steps in '+label+' '+repr(missing))
    require('hs_response_exists' not in short('existence'), 'old history used by new construction')
    require('self_exists' not in short('comparison'), 'positive example used as comparison')
    require(not {'self_split_boundary','self_four_boundary','self_four_conflict'} & short('existence'),
            'test case in positive example')
    require('self_exists' not in short('four'), 'positive example used in four coordinates')
    lines = ['module\tkind\tname\tfirst_use\tproposition_inputs\tlocal_dependencies']
    for n,(m,k) in sorted(named.items()):
        full = ns+n
        require(full in model, 'unreachable declaration '+n)
        require(data[full][0]==k, 'kind mismatch '+n)
        scope = next((key for key in checks if full in checks[key]),'model')
        args = [var+'='+head for var,p,head,_ in props.get(full,[]) if p]
        local = sorted(key for key in named if ns+key in data[full][2])
        lines.append('\t'.join([m,k,n,scope,','.join(args) or '-',','.join(local) or '-']))
    totals = dict(checkpoint=verify.BASE, modules=len(SELF), reachable=len(model),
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
    parser.add_argument('--refresh', action='store_true', help='replay and replace the projection ledger')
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
        require((OUT/name).read_bytes() == content, 'changed projection ledger '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes()) == raw, 'kernel ledger mismatch')
    print('Verified all',len(named),'new declarations. Checked projection, the derived cycle, records and the comparison plane.')
    if args.inventory:
        print('Saved results checked. No Lean process started.')


if __name__ == '__main__':
    main()

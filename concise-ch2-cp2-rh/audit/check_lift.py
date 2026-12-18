"""Check recovery from the unit column, directional equality and paired changes."""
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
from check_self import SELF

OUT = ROOT/'verification'/'lift'
LIFT = tuple('RHLift'+name for name in """
Square Contact Axes Orbit Return Equality Recovery Separation Travel Proxy Detect Column Criterion Boundary Closure
""".split())
PROFILES = {
    'square': ['lift_square'],
    'contact': ['lift_contact', 'lift_detect'],
    'axis': ['lift_at_mark', 'lift_two_axes', 'lift_equality'],
    'travel': ['lift_travel'],
    'proxy': ['lift_proxy'],
    'coverage': ['lift_decide_cell', 'lift_whole', 'lift_reports'],
    'cycle': ['lift_column_cycle'],
    'recovery': ['lift_column', 'lift_column_point'],
    'alternate': ['lift_return', 'lift_agree'],
    'alternate_recovery': ['lift_recover'],
    'equivalence': ['lift_criterion', 'lift_projection_iff', 'lift_recognition_iff', 'lift_restored'],
    'record': ['lift_record_iff'],
    'existence': ['lift_exists'],
    'comparison': ['lift_split_boundary'],
    'four': ['lift_four_boundary', 'lift_four_blank'],
}
ROOTS = tuple(dict.fromkeys(n for group in PROFILES.values() for n in group))


def sources(base):
    old = [*verify.LOCAL, *ZONAL, *FRAME, *CAL, *NINE, *REPEAT, *DIRECTION, *READING, *EARLY, *LOCAL, *SELF]
    order = [*base.CHAPTERS, *old, *LIFT]
    require({f.stem for f in ROOT.glob('RHLift*.lean')} - set(verify.LOCAL) == set(LIFT), 'unexpected sources')
    named, need = {}, {'RHLiftClosure'}
    for m in reversed([*old, *LIFT]):
        if m not in need:
            continue
        src = (ROOT/(m+'.lean')).read_text()
        imports = re.findall(r'^import ([\w.]+)$', src, re.M)
        require(all(d == 'Init' or d in order[:order.index(m)] for d in imports), 'import in '+m)
        need.update(imports)
        if m not in LIFT:
            continue
        decls = re.findall(r'^(?:noncomputable )?(def|inductive|abbrev|theorem) (\w+)', src, re.M)
        require([n for _, n in decls] == re.findall(r'^#print axioms (\w+)$', src, re.M),
                'missing axiom listing in '+m)
        for kind, n in decls:
            require(kind == 'theorem', 'new input definition in '+m)
            require(n not in named, 'duplicate '+n)
            named[n] = [m, kind]
    require(set(LIFT) <= need, 'unreachable module')
    return [m for m in old if m in need] + list(LIFT), named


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
        driver = 'import RHLiftClosure\nimport Response\n' + audit
        # The shorter forward route does not need the old full history.
        # Replay that control separately and also corrupt the new proof.
        start = driver.index('  let some (.thmInfo original) := input[')
        end = driver.index('  let count ← record input checked', start)
        old = driver[start:end]
        require(old.count('Joint.hs_response_exists') == 1, 'unexpected control')
        new = old.replace('Joint.hs_response_exists','Joint.RH.lift_exists').replace(
            'ModularAudit.invalid','ModularAudit.invalidColumn').replace(
            'Corrupted existence proof rejected','Corrupted column proof rejected')
        driver = driver[:end] + new + driver[end:]
        for name in ['roots', 'groups', 'audit.json']:
            require(driver.count('"'+name+'"') == 1, 'unexpected driver')
            driver = driver.replace('"'+name+'"', '"lift-'+name+'"')
        (base.BUILD/'LiftCheck.lean').write_text(driver)
        write = ns.removesuffix('RH.')+'hs_member_write'
        reference = ns.removesuffix('RH.')+'hs_response_exists'
        roots = [ns+n for n in ROOTS] + [write,reference]
        (base.BUILD/'lift-roots').write_text('\n'.join(roots))
        (base.BUILD/'lift-groups').write_text('\n'.join(
            ' '.join([label]+[ns+n for n in roots]) for label,roots in PROFILES.items()))
        cmd = base.guard.command(str(base.LEAN), [*base.FLAGS, '-R', '.', 'LiftCheck.lean'])
        require(base.guard.supervise(cmd, fd) == 0, 'local replay failed')
        return (base.BUILD/'lift-audit.json').read_bytes()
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
    expected = {
        'lift_interchange': 'sym loop off p q eu ui ej jb hit',
        'lift_reverse': 'sym loop off p eu ve',
        'lift_square': 'sym loop off',
        'lift_contact': 'sym loop off run',
        'lift_detect': 'sym loop off run p xi iy',
        'lift_quiet': 'sym zero miss',
        'lift_other': 'sym loop run rot fe ft',
        'lift_split': 'loop reach project',
        'lift_hidden': 'sym loop run rot fe project test zero de df ex fx',
        'lift_together': 'sym reach xy hx hy',
        'lift_missed': 'sym loop run rot fe test zero de df xy hx fx ey',
        'lift_orbit': 'sym loop run rot fe project test zero xy',
        'lift_total': 'sym loop off run project orbit',
        'lift_return': 'sym loop run rot fe project test',
        'lift_agree': 'sym loop run rot fe project test nk',
        'lift_equality': '',
        'lift_test': 'eq a a a a a',
        'lift_all': 'sym loop off run back h eq',
        'lift_from_motion': 'sym loop whole rot fe back both move',
        'lift_at_mark': 'eq',
        'lift_cross': 'sym loop roots rot fe project eq',
        'lift_cycle': 'sym loop roots rot fe project eq',
        'lift_recover': 'h',
        'lift_two_axes': 'eq a a',
        'lift_step': 'sym eq',
        'lift_at_other': 'sym rot fe project',
        'lift_cover': 'sym loop run rot fe eq',
        'lift_blank': 'sym loop run rot fe eq',
        'lift_blanks': 'za zb',
        'lift_keep_blank': 'zero p ab',
        'lift_leave': 'sym loop run zero m oe eb',
        'lift_arrive': 'sym loop run rot fe zero cover m oe ea',
        'lift_travel': 'sym loop run rot fe zero cover m oe a a',
        'lift_partner': 'sym loop run rot fe zero cover ke',
        'lift_silent': 'sym loop run rot fe zero cover project ke',
        'lift_proxy': 'sym loop run rot fe eq a',
        'lift_decide_unit': 'sym loop run proxy ke',
        'lift_decide_along': 'p uk h',
        'lift_decide_across': 'rot ku yv h',
        'lift_decide_cell': 'sym loop run rot fe eq',
        'lift_whole': 'sym loop run rot fe eq',
        'lift_reports': 'rest',
        'lift_column_cycle': 'sym loop run rot fe eq column',
        'lift_column': 'rest column',
        'lift_column_point': 'rest point a',
        'lift_unit_contact': 'sym equal a',
        'lift_necessary': 'h',
        'lift_criterion': '',
        'lift_projection_iff': 'rest',
        'lift_recognition_iff': 'rest',
        'lift_restored': 'h',
        'lift_split_boundary': '',
        'lift_four_boundary': '',
        'lift_four_blank': '',
        'lift_record': 's loop',
        'lift_record_iff': '',
        'lift_exists': '',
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
        if label in ('square','contact','axis','travel','proxy','coverage','cycle',
                     'recovery','alternate','alternate_recovery'):
            require(not names & late, 'late premise in '+label+' '+repr(names & late))
            if label not in ('recovery', 'alternate_recovery'):
                require('DirectionTests' not in names, 'later tests in '+label)
        if label in ('square','contact','axis','travel','proxy','coverage','alternate'):
            require(not names & {'early_cycle','early_orbit','local_reconstruct','local_short_fibre',
                    'local_rank_iff','local_pin_fibre','local_comparison'},'cycle used in '+label)
        if label in ('square','contact'):
            require(not names & {'LocalStep','hs_perp_motion','ContactTransport','Slide','WholeReading'},
                    'transversal used in '+label)
        if label in ('axis','travel','proxy'):
            require(not names & {'RawRead','WholeReading','Slide'}, 'late input in '+label)
        # The original slide uses projection at the unit once lift_whole has
        # established readings. Neither projection lemma may supply those readings.
        if label == 'coverage':
            require(not names & {'raw_projection', 'local_proxy'}, 'projection in cell construction')
        if label in ('coverage','cycle','recovery'):
            require(not names & {'lift_total','lift_return','lift_recover','lift_cycle','self_project',
                                  'self_identify','self_criterion','self_witness','self_cross',
                                  'self_fibre','hs_response_exists'},
                    'alternate argument in '+label)
    for label,required in {
        'square':'lift_interchange repeat_roots repeat_fixed raw_second',
        'contact':'lift_contact contact_fixed raw_second',
        'axis':'lift_equality whole',
        'travel':'contact_predecessor contact_conjugate lift_leave lift_arrive',
        'proxy':'lift_cover lift_two_axes lift_travel lift_partner lift_silent',
        'coverage':'lift_proxy lift_decide_cell lift_detect raw_whole self_return_iff lift_square',
        'cycle':'lift_whole lift_two_axes local_slide local_proxy raw_projection early_diag_silent early_cycle',
        'recovery':'lift_square lift_column_cycle early_recover',
        'alternate':'lift_hidden lift_missed lift_orbit lift_total lift_agree',
        'alternate_recovery':'lift_cycle lift_return lift_cross early_recover',
        'equivalence':'lift_column lift_necessary lift_unit_contact lift_from_motion self_witness',
        'record':'lift_record lift_criterion local_kernels hs_member_rule hs_member_read',
        'existence':'lift_record hs_direct_entry hs_exact_decode',
        'comparison':'self_split_witness lift_from_motion isotropic lift_square',
        'four':'self_four_boundary lift_test self_four_conflict lift_square',
    }.items():
        missing = set(required.split()) - short(label)
        require(not missing, 'missing steps in '+label+' '+repr(missing))
    require('hs_response_exists' not in short('existence'), 'old history used by new construction')
    require('lift_exists' not in short('comparison'), 'positive example used as comparison')
    require(not {'self_split_boundary','self_four_boundary','self_four_conflict',
                 'lift_split_boundary','lift_four_boundary','lift_four_blank'} & short('existence'),
            'test case in positive example')
    require('lift_exists' not in short('four'), 'positive example used in four coordinates')
    lines = ['module\tkind\tname\tfirst_use\tproposition_inputs\tlocal_dependencies']
    for n,(m,k) in sorted(named.items()):
        full = ns+n
        require(full in model, 'unreachable declaration '+n)
        require(data[full][0]==k, 'kind mismatch '+n)
        scope = next((key for key in checks if full in checks[key]),'model')
        args = [var+'='+head for var,p,head,_ in props.get(full,[]) if p]
        local = sorted(key for key in named if ns+key in data[full][2])
        lines.append('\t'.join([m,k,n,scope,','.join(args) or '-',','.join(local) or '-']))
    totals = dict(checkpoint=verify.BASE, modules=len(LIFT), reachable=len(model),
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
    parser.add_argument('--refresh', action='store_true', help='replay and replace the column ledger')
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
        require((OUT/name).read_bytes() == content, 'changed column ledger '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes()) == raw, 'kernel ledger mismatch')
    print('Verified all',len(named),'new declarations. Checked the unit column, the derived cycle, records and both comparison models.')
    if args.inventory:
        print('Saved results checked. No Lean process started.')


if __name__ == '__main__':
    main()

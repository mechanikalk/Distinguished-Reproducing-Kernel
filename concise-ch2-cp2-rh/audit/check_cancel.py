"""Replay local cancellation, kernel selection, and the two separating examples."""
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
from check_lift import LIFT
from check_spin import SPIN
from check_blank import BLANK
from check_step import STEP

OUT = ROOT/'verification'/'cancel'
CANCEL = tuple('RHCancel'+name for name in """
Access Output Marks Transverse Rank Inverse Return Column Plane Criterion Selection Datum Boundary Closure
""".split())
PROFILES = {
    'access': ['cancel_start', 'cancel_access', 'cancel_turn'],
    'silent': ['cancel_visible', 'cancel_predecessor', 'cancel_hidden'],
    'marks': ['cancel_marks'],
    'transverse': ['cancel_transverse', 'cancel_direction'],
    'rank': ['cancel_rank'],
    'inverse': ['cancel_left', 'cancel_alias'],
    'column': ['cancel_diagonal', 'cancel_raw'],
    'recovery': ['cancel_recover'],
    'expand': ['cancel_expand', 'cancel_from_box'],
    'plane': ['cancel_plane'],
    'criterion': ['cancel_criterion', 'cancel_column_iff', 'cancel_diagonal_iff'],
    'joint': ['cancel_joint'],
    'equation': ['cancel_equation'],
    'selection': ['cancel_selection'],
    'historical': ['cancel_datum'],
    'comparison': ['cancel_split'],
    'four': ['cancel_obstruction', 'cancel_conflict'],
    'record': ['cancel_record'],
    'existence': ['cancel_exists'],
}
ROOTS = tuple(dict.fromkeys(n for group in PROFILES.values() for n in group))


def sources(base):
    old = [*verify.LOCAL, *ZONAL, *FRAME, *CAL, *NINE, *REPEAT, *DIRECTION, *READING, *EARLY, *LOCAL, *SELF, *LIFT, *SPIN, *BLANK, *STEP]
    order = [*base.CHAPTERS, *old, *CANCEL]
    require({f.stem for f in ROOT.glob('RHCancel*.lean')} - set(verify.LOCAL) == set(CANCEL), 'unexpected sources')
    named, need = {}, {'RHCancelClosure'}
    for m in reversed([*old, *CANCEL]):
        if m not in need:
            continue
        src = (ROOT/(m+'.lean')).read_text()
        imports = re.findall(r'^import ([\w.]+)$', src, re.M)
        require(all(d == 'Init' or d in order[:order.index(m)] for d in imports), 'import in '+m)
        need.update(imports)
        if m not in CANCEL:
            continue
        decls = re.findall(r'^(?:noncomputable )?(def|inductive|abbrev|theorem) (\w+)', src, re.M)
        require([n for _, n in decls] == re.findall(r'^#print axioms (\w+)$', src, re.M),
                'missing axiom listing in '+m)
        for kind, n in decls:
            require(kind == 'theorem', 'unexpected declaration in '+m)
            require(n not in named, 'duplicate '+n)
            named[n] = [m, 'definition' if kind == 'def' else kind]
    require(set(CANCEL) <= need, 'unreachable module')
    return [m for m in old if m in need] + list(CANCEL), named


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
        driver = 'import RHCancelClosure\nimport Response\n' + audit
        # The shorter forward route does not need the old full history.
        # Replay that control separately and also corrupt the new proof.
        start = driver.index('  let some (.thmInfo original) := input[')
        end = driver.index('  let count ← record input checked', start)
        old = driver[start:end]
        require(old.count('Joint.hs_response_exists') == 1, 'unexpected control')
        new = old.replace('Joint.hs_response_exists','Joint.RH.cancel_exists').replace(
            'ModularAudit.invalid','ModularAudit.invalidCancel').replace(
            'Corrupted existence proof rejected','Corrupted selection proof rejected')
        driver = driver[:end] + new + driver[end:]
        for name in ['roots', 'groups', 'audit.json']:
            require(driver.count('"'+name+'"') == 1, 'unexpected driver')
            driver = driver.replace('"'+name+'"', '"cancel-'+name+'"')
        (base.BUILD/'CancelCheck.lean').write_text(driver)
        write = ns.removesuffix('RH.')+'hs_member_write'
        reference = ns.removesuffix('RH.')+'hs_response_exists'
        roots = [ns+n for n in ROOTS] + [write,reference]
        (base.BUILD/'cancel-roots').write_text('\n'.join(roots))
        (base.BUILD/'cancel-groups').write_text('\n'.join(
            ' '.join([label]+[ns+n for n in roots]) for label,roots in PROFILES.items()))
        cmd = base.guard.command(str(base.LEAN), [*base.FLAGS, '-R', '.', 'CancelCheck.lean'])
        require(base.guard.supervise(cmd, fd) == 0, 'local replay failed')
        return (base.BUILD/'cancel-audit.json').read_bytes()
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
        'cancel_access': 'sym zero back a a',
        'cancel_activate': 'sym loop run zero m ff one back',
        'cancel_alias': 'total one left',
        'cancel_axis': 'sym loop run total both fe',
        'cancel_blank': 'geo',
        'cancel_canonical': 'h',
        'cancel_column': 'sym loop run zero peak m ff fe vis trans xe ye xy',
        'cancel_column_iff': 'geo',
        'cancel_conflict': '',
        'cancel_criterion': '',
        'cancel_datum': 'h',
        'cancel_diagonal': 'sym zero point a',
        'cancel_diagonal_iff': 'geo',
        'cancel_direction': 'sym loop run total hidden peak fx',
        'cancel_distinct': 'sym loop ff zero m we fw',
        'cancel_equation': 's loop',
        'cancel_exists': '',
        'cancel_expand': 'geo column',
        'cancel_fix_other': 'sym loop zero both axis m oo fb br',
        'cancel_fixed': 'point',
        'cancel_forward': 'sym total ax',
        'cancel_four': '',
        'cancel_four_none': '',
        'cancel_from_box': 'geo point',
        'cancel_global': 'sym loop run zero ff fe one back eq',
        'cancel_graph': 's first second',
        'cancel_hidden': 'sym loop run zero m en no ex fx',
        'cancel_identity': 'sym loop run zero total both axis m oo xy',
        'cancel_joint': 'point geo',
        'cancel_land': 'sym loop zero total fe eb xe bx',
        'cancel_left': 'sym loop run zero m fe both en no',
        'cancel_local': 'sym ax a a a a a',
        'cancel_marks': 'sym loop run zero m ff one back column',
        'cancel_normal': 'sym loop run zero m ff fe vis one ep pf',
        'cancel_obstruction': '',
        'cancel_peak': 'sym loop run zero m fe trans a a',
        'cancel_peak_test': 'sym loop zero m fe xe fx ke',
        'cancel_plane': 'point geo',
        'cancel_point': 's',
        'cancel_predecessor': 'sym loop zero total ff fe vis one',
        'cancel_rank': 'sym loop run zero peak m ff fe vis trans a a',
        'cancel_raw': 'sym zero diag a',
        'cancel_read': 'sym loop run total trans same all',
        'cancel_reciprocal': 'sym one pf we pw',
        'cancel_record': 's loop',
        'cancel_recover': 'sym loop ff total ax one back run zero column',
        'cancel_reference': 'sym zero fe peak vis trans ke ex',
        'cancel_replace': 'h eu fu',
        'cancel_restrict': 'geo',
        'cancel_reverse': 'sym loop run zero m fe en no',
        'cancel_right': 'onto one left',
        'cancel_selection': 'point loop',
        'cancel_split': '',
        'cancel_start': 'sym loop ff roots total one back',
        'cancel_still': 'sym loop total p ft te',
        'cancel_then': 'm n',
        'cancel_transverse': 'sym loop run zero m ff fe vis one hidden a',
        'cancel_turn': 'sym loop ff fe zero back xu',
        'cancel_unseen': 'sym loop run silent',
        'cancel_visible': 'sym loop run zero total ff fe one back',
    }
    require(set(expected) == set(named), 'missing binder check')
    for name,names in expected.items():
        actual = [v for v,p,_,_ in props[ns+name] if p]
        require(actual == names.split(), 'unexpected premises '+name+' '+repr(actual))
    def short(label):
        return {n.split('.')[-1] for n in checks[label]}
    # These checks refer to transitive dependencies of kernel terms,
    # including the types of the declarations used by each proof.
    early = {'access','silent','marks','transverse','rank','inverse','column'}
    for label, reach in checks.items():
        names = short(label)
        if label not in {'comparison','four','existence'}:
            require(not any('.Split.' in n or '.FieldModel.' in n or '.ClaudeModel.' in n
                            for n in reach), 'concrete model in '+label)
        if label in early | {'recovery','expand','plane'}:
            forbidden = {'rax_solution','rw_marked','contact_chart','hs_member','datum',
                         'DirectionTests','contact_direction_iff','step_equivalence',
                         'step_restore','step_marks','step_frontier','PointReturn',
                         'hs_response_exists','spin_criterion','blank_column'}
            require(not names & forbidden, 'solution or frame in '+label+' '+repr(names & forbidden))
        if label in early:
            derived = {'step_both','step_axis','step_total','step_cancel','step_forward',
                       'step_restrict','step_reflect','lift_equality','lift_two_axes',
                       'Slide','WholeReading','Bridge','hs_perp_motion','spin_canonical'}
            require(not names & derived, 'downstream result used in '+label+' '+repr(names & derived))
        if label in {'joint','selection','equation','criterion','plane','record'}:
            require('datum' not in names and 'hs_exact_criterion' not in names,
                    'historical predicate in local proof '+label)
    for label,required in {
        'access':'TestAt cancel_start cancel_turn blank_hidden blank_unseen lift_square',
        'silent':'cancel_unseen cancel_replace cancel_predecessor cancel_turn',
        'marks':'cancel_activate cancel_distinct cancel_still cancel_reciprocal cancel_access',
        'transverse':'cancel_normal cancel_peak_test',
        'rank':'cancel_column cancel_reference cancel_land cancel_read',
        'inverse':'cancel_reverse cancel_then cancel_identity cancel_fix_other step_input',
        'column':'A Agree Row RawRead',
        'recovery':'cancel_marks cancel_predecessor cancel_hidden cancel_transverse cancel_direction cancel_rank cancel_left cancel_alias step_proxy step_reflect step_all',
        'expand':'cancel_recover cancel_diagonal cancel_global spin_canonical',
        'plane':'cancel_rank cancel_left cancel_right local_one_misses local_span local_slide',
        'criterion':'cancel_diagonal cancel_raw cancel_restrict cancel_expand step_fixed_criterion',
        'joint':'cancel_from_box step_joint step_power step_density step_operators local_faces',
        'equation':'local_faces contact_multiply am_move ag_rows',
        'selection':'cancel_joint cancel_graph cancel_equation rax_same_mark',
        'historical':'datum hs_exact_criterion cancel_point cancel_canonical calibration_unique calibration_return cancel_equation',
        'comparison':'cancel_restrict step_split_boundary blank_switch',
        'four':'cancel_four cancel_four_none no_pair_separates av_separate self_four_conflict',
        'record':'cancel_criterion cancel_selection hs_member_rule',
        'existence':'cancel_record hs_direct_entry hs_both_inputs',
    }.items():
        missing = set(required.split()) - short(label)
        require(not missing, 'missing steps in '+label+' '+repr(missing))
    require(not {'cancel_four','cancel_split','cancel_obstruction','hs_response_exists',
                 'cancel_datum'} & short('existence'), 'control used by the construction')
    for label in ('comparison','four'):
        require('cancel_exists' not in short(label), 'positive example used by '+label)
    lines = ['module\tkind\tname\tfirst_use\tproposition_inputs\tlocal_dependencies']
    for n,(m,k) in sorted(named.items()):
        full = ns+n
        require(full in model, 'unreachable declaration '+n)
        require(data[full][0]==k, 'kind mismatch '+n)
        scope = next((key for key in checks if full in checks[key]),'model')
        args = [var+'='+head for var,p,head,_ in props.get(full,[]) if p]
        local = sorted(key for key in named if ns+key in data[full][2])
        lines.append('\t'.join([m,k,n,scope,','.join(args) or '-',','.join(local) or '-']))
    totals = dict(checkpoint=verify.BASE, modules=len(CANCEL), reachable=len(model),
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
    parser.add_argument('--refresh', action='store_true', help='replay and replace the selection ledger')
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
        require((OUT/name).read_bytes() == content, 'changed selection ledger '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes()) == raw, 'kernel ledger mismatch')
    print('Verified all',len(named),'new declarations. Checked local cancellation, the cubic equation, both placements and both separating examples.')
    if args.inventory:
        print('Saved results checked. No Lean process started.')


if __name__ == '__main__':
    main()

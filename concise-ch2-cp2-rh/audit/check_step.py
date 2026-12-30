"""Check the point relation fixed point, unit recovery and comparison examples."""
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

OUT = ROOT/'verification'/'step'
STEP = tuple('RHStep'+name for name in """
Point Row Access Forward Cross Axes Proxy Reflect Return Fixed Example Boundary Common Density Power Volume Joint Closure
""".split())
PROFILES = {
    'fixed': ['step_fixed', 'step_stable'],
    'rows': ['step_both', 'step_cancel', 'step_output'],
    'access': ['step_start', 'step_live', 'step_across'],
    'marks': ['step_marks'],
    'proxy': ['step_proxy'],
    'reflection': ['step_reflect', 'step_all'],
    'restore': ['step_restore'],
    'recognition': ['step_recognize', 'step_diagonal'],
    'geometry': ['step_equivalence'],
    'equivalence': ['step_criterion', 'step_frontier', 'step_fixed_criterion'],
    'record': ['step_record', 'step_record_iff'],
    'common': ['step_common'],
    'operators': ['step_operators'],
    'cycle': ['step_cycle'],
    'density': ['step_density','step_power'],
    'joint': ['step_joint'],
    'selection': ['step_selection'],
    'volume': ['step_volume','step_normalization'],
    'existence': ['step_joint_exists'],
    'counterexample': ['step_no_blank'],
    'comparison': ['step_split_boundary', 'step_split_obstruction'],
    'four': ['step_four_fixed'],
}
ROOTS = tuple(dict.fromkeys(n for group in PROFILES.values() for n in group))


def sources(base):
    old = [*verify.LOCAL, *ZONAL, *FRAME, *CAL, *NINE, *REPEAT, *DIRECTION, *READING, *EARLY, *LOCAL, *SELF, *LIFT, *SPIN, *BLANK]
    order = [*base.CHAPTERS, *old, *STEP]
    require({f.stem for f in ROOT.glob('RHStep*.lean')} - set(verify.LOCAL) == set(STEP), 'unexpected sources')
    named, need = {}, {'RHStepClosure'}
    for m in reversed([*old, *STEP]):
        if m not in need:
            continue
        src = (ROOT/(m+'.lean')).read_text()
        imports = re.findall(r'^import ([\w.]+)$', src, re.M)
        require(all(d == 'Init' or d in order[:order.index(m)] for d in imports), 'import in '+m)
        need.update(imports)
        if m not in STEP:
            continue
        decls = re.findall(r'^(?:noncomputable )?(def|inductive|abbrev|theorem) (\w+)', src, re.M)
        require([n for _, n in decls] == re.findall(r'^#print axioms (\w+)$', src, re.M),
                'missing axiom listing in '+m)
        for kind, n in decls:
            require(kind == 'theorem' or (kind,n,m) in {
                ('def','StepForward','RHStepForward'), ('def','PointReturn','RHStepPoint')},
                    'unexpected declaration in '+m)
            require(n not in named, 'duplicate '+n)
            named[n] = [m, 'definition' if kind == 'def' else kind]
    require(set(STEP) <= need, 'unreachable module')
    return [m for m in old if m in need] + list(STEP), named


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
        driver = 'import RHStepClosure\nimport Response\n' + audit
        # The shorter forward route does not need the old full history.
        # Replay that control separately and also corrupt the new proof.
        start = driver.index('  let some (.thmInfo original) := input[')
        end = driver.index('  let count ← record input checked', start)
        old = driver[start:end]
        require(old.count('Joint.hs_response_exists') == 1, 'unexpected control')
        new = old.replace('Joint.hs_response_exists','Joint.RH.step_exists').replace(
            'ModularAudit.invalid','ModularAudit.invalidStep').replace(
            'Corrupted existence proof rejected','Corrupted step proof rejected')
        driver = driver[:end] + new + driver[end:]
        for name in ['roots', 'groups', 'audit.json']:
            require(driver.count('"'+name+'"') == 1, 'unexpected driver')
            driver = driver.replace('"'+name+'"', '"step-'+name+'"')
        (base.BUILD/'StepCheck.lean').write_text(driver)
        write = ns.removesuffix('RH.')+'hs_member_write'
        reference = ns.removesuffix('RH.')+'hs_response_exists'
        roots = [ns+n for n in ROOTS] + [write,reference]
        (base.BUILD/'step-roots').write_text('\n'.join(roots))
        (base.BUILD/'step-groups').write_text('\n'.join(
            ' '.join([label]+[ns+n for n in roots]) for label,roots in PROFILES.items()))
        cmd = base.guard.command(str(base.LEAN), [*base.FLAGS, '-R', '.', 'StepCheck.lean'])
        require(base.guard.supervise(cmd, fd) == 0, 'local replay failed')
        return (base.BUILD/'step-audit.json').read_bytes()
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
        'step_common': 'geo',
        'step_live_diagonal': 'geo fixed a a a',
        'step_operators': 'geo fixed',
        'step_cycle': 'geo',
        'step_density': "w k' l'",
        'step_power': 'w',
        'step_joint': 'geo fixed',
        'step_selection': 'geo',
        'step_joint_exists': '',
        'step_volume': 'unit',
        'step_normalization': 'unit',
        'step_refl': '',
        'step_reflexive': 'loops',
        'step_twice': '',
        'step_rows_fixed': 'h',
        'step_stable': '',
        'step_fixed': 'zero',
        'step_input': 'ex fx h',
        'step_output': 'h row',
        'step_total': 'rows',
        'step_project': 'total',
        'step_both': 'rows a a',
        'step_cancel': 'rows a a a',
        'step_restrict': 'eq',
        'step_start': 'sym loop roots total share',
        'step_live': 'sym loop run zero rows ff share',
        'step_scale': 'sym loop run zero rows we fw fx live',
        'step_across': 'sym loop run zero rows ff we fw ej fv p ft et',
        'step_forward': 'sym rows ax',
        'step_conjugate': 'sym m p',
        'step_silent': 'm h fx',
        'step_travel': 'sym loop run zero rows ax we fw step fr live',
        'step_cross': 'sym loop zero both m ow we qe qv ez same',
        'step_block': 'sym zero m ow cancel scale we fw fv wv zy yv bv p bz',
        'step_exclude': 'sym loop zero both m ow cancel scale fw fv reach we qe wv qv eb bv',
        'step_marks': 'sym loop run zero rows ax ff share',
        'step_axis': 'sym loop run rows fe',
        'step_visible': 'sym loop run rows ff fe xu',
        'step_unit': 'loop zero sym total fe',
        'step_transverse': 'sym loop run rows ff fe vis ex',
        'step_other': 'sym loop run zero ff fe vis',
        'step_ref': 'sym loop run zero rows fe vis ff ke ex',
        'step_hit': 'sym loop run zero rows fe vis ff m ke xe',
        'step_proxy': 'sym loop run zero rows fe vis ff m a',
        'step_reflect': 'sym loop run rows fe m proxy a a a',
        'step_blank': 'sym loop rows m direct zero xu yv',
        'step_all': 'sym loop run rows ff fe vis m direct xu yv',
        'step_restore': 'sym loop ff roots rows ax share',
        'step_equivalence': '',
        'step_diagonal': 'recognize',
        'step_recognize': 'zero recognize',
        'step_criterion': '',
        'step_frontier': 'geo',
        'step_fixed_criterion': '',
        'step_no_blank': '',
        'step_split_boundary': '',
        'step_split_obstruction': '',
        'step_four_boundary': '',
        'step_four_fixed': '',
        'step_record': 's loop',
        'step_record_iff': '',
        'step_exists': '',
    }
    require(named.get('StepForward') == ['RHStepForward','definition'], 'missing auxiliary test')
    require(named.get('PointReturn') == ['RHStepPoint','definition'], 'missing point relation')
    require(set(expected) == set(named) - {'StepForward','PointReturn'}, 'missing binder check')
    for name,names in expected.items():
        actual = [v for v,p,_,_ in props[ns+name] if p]
        require(actual == names.split(), 'unexpected premises '+name+' '+repr(actual))
    def short(label):
        return {n.split('.')[-1] for n in checks[label]}
    late = {'rax_solution','rw_marked','hs_frame_restore','hs_frame_supply','hs_rebuild',
            'contact_chart','raw_diagonal','contact_direction_iff','hs_shared','hs_member',
            'datum','local_solution','early_solution','ap_value','rs_turns','CalFirst','CalSecond',
            'hs_response_exists','self_criterion','lift_criterion','lift_necessary','self_witness',
            'self_point','spin_recognition','spin_criterion'}
    for label,reach in checks.items():
        names = short(label)
        if label not in ('comparison','existence','four','volume'):
            require(not any('.Split.' in n or '.FieldModel.' in n or '.ClaudeModel.' in n
                            for n in reach), 'concrete model in '+label)
        if label not in ('equivalence','record','existence','comparison','four','operators','common',
                         'cycle','density','joint','selection','volume'):
            require(not names & late, 'late premise in '+label+' '+repr(names & late))
            require(not names & {'DirectionTests','lift_column','lift_column_cycle','early_cycle',
                                 'local_reconstruct','hs_perp_motion','Bridge','WholeReading','Slide',
                                 'spin_motion','spin_canonical','spin_graph','blank_motion',
                                 'spin_reach','blank_marks','blank_restore','lift_step',
                                 'lift_two_axes','lift_at_mark','lift_proxy','lift_whole'},
                    'later geometry in '+label)
        if label in ('operators','common'):
            require(not names & late, 'previous solution used in '+label+' '+repr(names & late))
        if label in ('density','joint','operators','common'):
            require(not names & {'DistinctAxis','datum','hs_response_exists','step_frontier',
                                 'step_criterion','early_solution','step_selection','step_volume',
                                 'step_normalization'}, 'unexpected shortcut in '+label)
        if label == 'common':
            require(not names & {'PointReturn','blank_switch','step_operators','step_live_diagonal'},
                    'point selection used in common geometry')
        if label == 'volume':
            require(not names & {'rax_solution','StepForward','AreaCompact','PlaneDet','PointReturn'},
                    'internal response used for dimension test')
        if label in ('marks','proxy','reflection','restore'):
            require(not names & {'step_restrict','step_equivalence','blank_recognize','blank_point',
                                 'step_fixed','step_recognize','blank_complete','blank_switch'},
                    'point or full comparison assumed in '+label)
        if label in ('fixed','counterexample'):
            require(not names & {'TestAt','TurnAt','LocalStep','Aligned','Paired','Match','Origin',
                                 'Reproduce','sx_quiet','self_point_iff','StepForward'},
                    'geometry in the point relation')
    for label,required in {
        'fixed':'A Agree Row PointReturn step_refl step_reflexive step_twice step_rows_fixed blank_switch',
        'rows':'step_total step_input step_output',
        'access':'blank_access blank_both blank_apart blank_output step_scale',
        'marks':'step_live step_travel step_exclude step_cross step_block step_conjugate step_cancel',
        'proxy':'step_ref step_hit step_other step_unit step_transverse',
        'reflection':'step_blank step_axis early_conj_line step_cancel',
        'restore':'step_marks step_visible step_proxy step_reflect step_all blank_test lift_equality',
        'recognition':'blank_recognize blank_switch',
        'geometry':'step_restrict step_restore blank_flow',
        'equivalence':'step_fixed step_recognize step_equivalence step_frontier blank_column',
        'record':'step_criterion step_fixed_criterion blank_record blank_inverse hs_member_rule hs_member_read',
        'common':'step_restore blank_motion lift_whole',
        'operators':'step_common step_fixed early_diag_silent early_alternatives early_joint early_self early_skew',
        'cycle':'step_live_diagonal early_alternatives',
        'density':'step_density metric_inverse_area partner_density response_det column_power rpow_faithful',
        'joint':'step_operators early_orbit early_recover contact_chart step_power step_density area_agreement local_faces rax_same_mark',
        'selection':'step_joint step_frontier',
        'volume':'volume_dimension volume_action response_volume double_injective',
        'existence':'step_joint step_exists step_record hs_direct_entry hs_exact_decode',
        'counterexample':'step_rows_fixed PointReturn',
        'comparison':'step_equivalence blank_split_boundary isotropic',
        'four':'step_four_boundary step_rows_fixed step_fixed_criterion blank_four_boundary',
    }.items():
        missing = set(required.split()) - short(label)
        require(not missing, 'missing steps in '+label+' '+repr(missing))
    require('hs_response_exists' not in short('existence'), 'old history used by new construction')
    require(not {'self_split_boundary','self_four_boundary','self_four_conflict',
                 'lift_split_boundary','lift_four_boundary','lift_four_step',
                 'spin_split_boundary','spin_split_clash','spin_four_boundary',
                 'blank_split_boundary','blank_four_boundary','step_split_boundary','step_split_obstruction',
                 'step_volume','step_normalization','step_no_blank','step_four_fixed','step_four_boundary'} & short('existence'),
            'test case in positive example')
    for label in ('comparison','four'):
        require('step_exists' not in short(label), 'positive example used by '+label)
    lines = ['module\tkind\tname\tfirst_use\tproposition_inputs\tlocal_dependencies']
    for n,(m,k) in sorted(named.items()):
        full = ns+n
        require(full in model, 'unreachable declaration '+n)
        require(data[full][0]==k, 'kind mismatch '+n)
        scope = next((key for key in checks if full in checks[key]),'model')
        args = [var+'='+head for var,p,head,_ in props.get(full,[]) if p]
        local = sorted(key for key in named if ns+key in data[full][2])
        lines.append('\t'.join([m,k,n,scope,','.join(args) or '-',','.join(local) or '-']))
    totals = dict(checkpoint=verify.BASE, modules=len(STEP), reachable=len(model),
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
    parser.add_argument('--refresh', action='store_true', help='replay and replace the step ledger')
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
        require((OUT/name).read_bytes() == content, 'changed step ledger '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes()) == raw, 'kernel ledger mismatch')
    print('Verified all',len(named),'new declarations. Checked point return, unit recovery, operators, density, selection and three comparison tables.')
    if args.inventory:
        print('Saved results checked. No Lean process started.')


if __name__ == '__main__':
    main()

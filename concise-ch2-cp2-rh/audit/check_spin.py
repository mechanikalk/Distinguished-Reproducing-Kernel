"""Check recovery of the perpendicular motion from pointwise comparisons."""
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

OUT = ROOT/'verification'/'spin'
SPIN = tuple('RHSpin'+name for name in """
Test Axes Edge Names Place Onto AxisEdge Motion Conjugate Identify Diagonal Corner Joint Canonical Criterion Point Boundary Closure
""".split())
PROFILES = {
    'reference': ['spin_reference', 'spin_mark', 'spin_edge'],
    'reach': ['spin_reach', 'spin_visible'],
    'placement': ['spin_place', 'spin_determined'],
    'onto': ['spin_onto'],
    'edge': ['spin_compare'],
    'diagonal': ['spin_diagonal', 'spin_pull', 'spin_corner'],
    'joint': ['spin_mark_unique', 'spin_joint'],
    'motion': ['spin_motion', 'spin_construct', 'spin_canonical'],
    'identification': ['spin_graph', 'spin_only'],
    'necessity': ['spin_trials'],
    'inverse': ['spin_inverse'],
    'canonical': ['spin_iff'],
    'period': ['spin_every', 'spin_law', 'spin_reproduction'],
    'point': ['spin_detect', 'spin_reduce'],
    'sufficient': ['spin_suffices'],
    'recovery': ['spin_forward'],
    'equivalence': ['spin_recognition'],
    'record': ['spin_record_iff'],
    'existence': ['spin_exists'],
    'comparison': ['spin_split_boundary', 'spin_split_clash'],
    'four': ['spin_four_boundary'],
}
ROOTS = tuple(dict.fromkeys(n for group in PROFILES.values() for n in group))


def sources(base):
    old = [*verify.LOCAL, *ZONAL, *FRAME, *CAL, *NINE, *REPEAT, *DIRECTION, *READING, *EARLY, *LOCAL, *SELF, *LIFT]
    order = [*base.CHAPTERS, *old, *SPIN]
    require({f.stem for f in ROOT.glob('RHSpin*.lean')} - set(verify.LOCAL) == set(SPIN), 'unexpected sources')
    named, need = {}, {'RHSpinClosure'}
    for m in reversed([*old, *SPIN]):
        if m not in need:
            continue
        src = (ROOT/(m+'.lean')).read_text()
        imports = re.findall(r'^import ([\w.]+)$', src, re.M)
        require(all(d == 'Init' or d in order[:order.index(m)] for d in imports), 'import in '+m)
        need.update(imports)
        if m not in SPIN:
            continue
        decls = re.findall(r'^(?:noncomputable )?(def|inductive|abbrev|theorem) (\w+)', src, re.M)
        require([n for _, n in decls] == re.findall(r'^#print axioms (\w+)$', src, re.M),
                'missing axiom listing in '+m)
        for kind, n in decls:
            require(kind == 'theorem' or (kind,n,m) == ('def','TurnAt','RHSpinTest'),
                    'unexpected declaration in '+m)
            require(n not in named, 'duplicate '+n)
            named[n] = [m, 'definition' if kind == 'def' else kind]
    require(set(SPIN) <= need, 'unreachable module')
    return [m for m in old if m in need] + list(SPIN), named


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
        driver = 'import RHSpinClosure\nimport Response\n' + audit
        # The shorter forward route does not need the old full history.
        # Replay that control separately and also corrupt the new proof.
        start = driver.index('  let some (.thmInfo original) := input[')
        end = driver.index('  let count ← record input checked', start)
        old = driver[start:end]
        require(old.count('Joint.hs_response_exists') == 1, 'unexpected control')
        new = old.replace('Joint.hs_response_exists','Joint.RH.spin_exists').replace(
            'ModularAudit.invalid','ModularAudit.invalidTurn').replace(
            'Corrupted existence proof rejected','Corrupted turn proof rejected')
        driver = driver[:end] + new + driver[end:]
        for name in ['roots', 'groups', 'audit.json']:
            require(driver.count('"'+name+'"') == 1, 'unexpected driver')
            driver = driver.replace('"'+name+'"', '"spin-'+name+'"')
        (base.BUILD/'SpinCheck.lean').write_text(driver)
        write = ns.removesuffix('RH.')+'hs_member_write'
        reference = ns.removesuffix('RH.')+'hs_response_exists'
        roots = [ns+n for n in ROOTS] + [write,reference]
        (base.BUILD/'spin-roots').write_text('\n'.join(roots))
        (base.BUILD/'spin-groups').write_text('\n'.join(
            ' '.join([label]+[ns+n for n in roots]) for label,roots in PROFILES.items()))
        cmd = base.guard.command(str(base.LEAN), [*base.FLAGS, '-R', '.', 'SpinCheck.lean'])
        require(base.guard.supervise(cmd, fd) == 0, 'local replay failed')
        return (base.BUILD/'spin-audit.json').read_bytes()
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
        'spin_quiet': 'sym',
        'spin_reciprocal': 'sym loop run fe',
        'spin_blank': 'sym loop run eq fe',
        'spin_axis': 'sym loop run eq fe',
        'spin_visible': 'sym loop run eq ff fe xu',
        'spin_response': 'sym loop run ff fe yv fy',
        'spin_axis_edge': 'sym loop jj p ey a fj fv xu yv',
        'spin_compare': 'sym loop run ff fe eq total xu yv',
        'spin_split_boundary': '',
        'spin_four_boundary': '',
        'spin_trials': 'sym loop run rot fe eq',
        'spin_iff': 'sym loop run ff fe eq',
        'spin_canonical': 'sym loop run ff fe eq one',
        'spin_only': 'sym loop run rot fe eq other across xu xv',
        'spin_period': 'sym loop run ff fe eq one xy yz zu uv',
        'spin_every': 'sym loop run ff fe eq one',
        'spin_law': 'sym loop run ff fe eq one a a',
        'spin_record': 's loop',
        'spin_record_iff': '',
        'spin_exists': '',
        'spin_conjugate': 'sym loop zero rot fe run slide oe xu pq',
        'spin_separate': 'sym loop zero rot fe run cover slide oe pf',
        'spin_normal': 'sym loop zero rot fe run cover slide oe pf qe quiet pc',
        'spin_first': 'sym loop zero rot fe run cover slide oe xu',
        'spin_required': 'h',
        'spin_reproduction': 'h',
        'spin_criterion': '',
        'spin_reflexive': 'h',
        'spin_same': 'sym loop run ff fe eq one',
        'spin_exact': 'sym loop run ff fe eq h',
        'spin_detect': 'sym loop run ff fe eq h a',
        'spin_suffices': 'h',
        'spin_necessary': 's',
        'spin_reduce': '',
        'spin_recognition': '',
        'spin_split_clash': '',
        'spin_reach': 'sym loop run ff fe eq one a',
        'spin_next': 'loop total',
        'spin_unit': 'sym loop ff fe eq fu',
        'spin_identify': 'sym loop zero rot fe run cover slide oe de df xu xv',
        'spin_graph': 'sym loop run rot fe eq',
        'spin_line': 'sym loop run fe eq reach proj ce ct live',
        'spin_step_axis': 'sym loop run fe eq reach fb bc',
        'spin_step_back': 'sym loop run fe eq reach ce fb cb',
        'spin_diagonal': 'sym loop run fe eq reach proj de ce m ea da',
        'spin_pull': 'sym loop run ff fe eq reach proj fd ce m fb cb',
        'spin_corner': 'sym loop run ff fe eq one reach proj ej',
        'spin_axis_match': 'sym loop run ff fe eq one reach proj ej xu ex',
        'spin_extend': 'sym loop run ff fe eq one xu ej',
        'spin_inverse': 'sym loop run ff fe eq one',
        'spin_mark_unique': 'sym loop run ff fe eq one ei ej',
        'spin_joint': 'sym loop run ff fe eq one',
        'spin_construct': 'sym loop run ff fe eq one',
        'spin_forward': 'h',
        'spin_motion': 'sym loop run ff fe eq total',
        'spin_recover': 'h',
        'spin_agree': 'sym reach',
        'spin_name': 'sym loop off run zero ss read',
        'spin_names': 'sym loop off run zero ss kk reach project p kt',
        'spin_project': 'sym loop ff fe reach names one',
        'spin_basis': 'sym loop run ff fe eq total',
        'spin_change': 'uv m',
        'spin_rename': 'xu uv',
        'spin_onto': 'sym loop run ff fe eq total',
        'spin_determined': 'sym loop run ff fe eq total xu xv',
        'spin_other_quiet': 'sym loop run fe reach fb',
        'spin_other_axis': 'sym loop run eq fe reach project ej',
        'spin_place': 'sym loop run eq fe reach ea fb',
        'spin_unique': 'sym loop run eq reach p fj first second',
        'spin_reference': 'ss tt st xu',
        'spin_mark': 'sym ss tt st xu',
        'spin_silent': 'sym p yp bv silent',
        'spin_edge': 'sym ss tt st xu yv hit',
    }
    require(named.get('TurnAt') == ['RHSpinTest','definition'], 'missing turn test')
    require(set(expected) == set(named) - {'TurnAt'}, 'missing binder check')
    for name,names in expected.items():
        actual = [v for v,p,_,_ in props[ns+name] if p]
        require(actual == names.split(), 'unexpected premises '+name+' '+repr(actual))
    def short(label):
        return {n.split('.')[-1] for n in checks[label]}
    late = {'rax_solution','rw_marked','hs_frame_restore','hs_frame_supply','hs_rebuild',
            'contact_chart','raw_diagonal','contact_direction_iff','hs_shared','hs_member',
            'datum','local_solution','early_solution','ap_value','rs_turns','CalFirst','CalSecond',
            'hs_response_exists','self_criterion','lift_criterion','lift_necessary','self_witness'}
    for label,reach in checks.items():
        names = short(label)
        if label not in ('comparison','existence','four'):
            require(not any('.Split.' in n or '.FieldModel.' in n or '.ClaudeModel.' in n
                            for n in reach), 'concrete model in '+label)
        if label not in ('equivalence','record','existence','comparison','four'):
            require(not names & late, 'late premise in '+label+' '+repr(names & late))
            if label not in ('recovery','sufficient'):
                require(not names & {'DirectionTests','lift_column','lift_column_cycle','early_cycle',
                                     'local_reconstruct'}, 'later tests in '+label)
        if label in ('reference','reach','placement','onto','edge','diagonal','joint'):
            later = names & {'hs_perp_motion','Bridge','WholeReading','Slide','spin_motion'}
            require(not later, 'motion used in '+label+' '+repr(later))
    require(not short('sufficient') & {'spin_necessary','spin_forward','spin_criterion','spin_recognition',
                                        'self_point','lift_unit_contact'}, 'converse used for sufficiency')
    require(not short('motion') & {'spin_graph','spin_conjugate','spin_first','WholeReading','Slide',
                                    'spin_trials','spin_period'}, 'later argument used to construct motion')
    for label,required in {
        'reference':'TurnAt spin_reference spin_silent',
        'reach':'spin_reach spin_visible',
        'placement':'spin_place spin_unique spin_determined',
        'onto':'spin_place spin_rename spin_onto',
        'edge':'spin_edge spin_visible spin_axis_edge',
        'diagonal':'spin_line spin_step_back spin_diagonal spin_pull spin_corner lift_equality',
        'joint':'spin_reach spin_corner spin_mark_unique spin_axis_match spin_extend spin_joint',
        'motion':'spin_onto spin_compare spin_motion spin_joint spin_construct spin_canonical',
        'identification':'spin_first spin_identify spin_graph spin_only',
        'necessity':'spin_graph spin_trials',
        'inverse':'spin_canonical spin_period spin_inverse spin_rename',
        'canonical':'spin_iff spin_graph spin_construct spin_trials',
        'period':'spin_canonical spin_period spin_inverse spin_every early_four_turns spin_conjugate spin_law',
        'recovery':'spin_joint spin_motion lift_square lift_column early_recover',
        'point':'spin_reflexive spin_canonical spin_same spin_blank spin_detect spin_exact',
        'sufficient':'spin_reflexive spin_canonical spin_detect lift_column early_recover',
        'equivalence':'spin_forward spin_required lift_criterion spin_trials spin_suffices spin_necessary',
        'record':'spin_record spin_recognition spin_criterion spin_reproduction local_kernels hs_member_rule hs_member_read',
        'existence':'spin_record hs_direct_entry hs_exact_decode',
        'comparison':'spin_required lift_split_boundary isotropic spin_same spin_split_clash',
        'four':'lift_four_boundary spin_construct lift_square',
    }.items():
        missing = set(required.split()) - short(label)
        require(not missing, 'missing steps in '+label+' '+repr(missing))
    require('hs_response_exists' not in short('existence'), 'old history used by new construction')
    require(not {'self_split_boundary','self_four_boundary','self_four_conflict',
                 'lift_split_boundary','lift_four_boundary','lift_four_blank',
                 'spin_split_boundary','spin_split_clash','spin_four_boundary'} & short('existence'),
            'test case in positive example')
    for label in ('comparison','four'):
        require('spin_exists' not in short(label), 'positive example used by '+label)
    lines = ['module\tkind\tname\tfirst_use\tproposition_inputs\tlocal_dependencies']
    for n,(m,k) in sorted(named.items()):
        full = ns+n
        require(full in model, 'unreachable declaration '+n)
        require(data[full][0]==k, 'kind mismatch '+n)
        scope = next((key for key in checks if full in checks[key]),'model')
        args = [var+'='+head for var,p,head,_ in props.get(full,[]) if p]
        local = sorted(key for key in named if ns+key in data[full][2])
        lines.append('\t'.join([m,k,n,scope,','.join(args) or '-',','.join(local) or '-']))
    totals = dict(checkpoint=verify.BASE, modules=len(SPIN), reachable=len(model),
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
    parser.add_argument('--refresh', action='store_true', help='replay and replace the turn ledger')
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
        require((OUT/name).read_bytes() == content, 'changed turn ledger '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes()) == raw, 'kernel ledger mismatch')
    print('Verified all',len(named),'new declarations. Checked the recovered motion, its period, records and both comparison models.')
    if args.inventory:
        print('Saved results checked. No Lean process started.')


if __name__ == '__main__':
    main()

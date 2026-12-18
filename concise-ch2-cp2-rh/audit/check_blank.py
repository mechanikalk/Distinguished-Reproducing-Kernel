"""Check point recognition at the blank and the derivation of perpendicularity."""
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

OUT = ROOT/'verification'/'blank'
BLANK = tuple('RHBlank'+name for name in """
Direction Test Access Step Cross Marks Point Return Criterion Boundary Closure
""".split())
PROFILES = {
    'switch': ['blank_switch', 'blank_recognize'],
    'reflection': ['blank_test'],
    'access': ['blank_access', 'blank_apart'],
    'step': ['blank_travel', 'blank_step'],
    'cross': ['blank_exclude'],
    'marks': ['blank_restore'],
    'point': ['blank_point'],
    'geometry': ['blank_geometry'],
    'motion': ['blank_motion', 'blank_readings'],
    'inverse': ['blank_inverse'],
    'extension': ['blank_complete'],
    'fixed': ['blank_fixed'],
    'recovery': ['blank_recover'],
    'column': ['blank_finish'],
    'equivalence': ['blank_criterion','blank_column'],
    'record': ['blank_record_iff','blank_record'],
    'existence': ['blank_exists'],
    'comparison': ['blank_split_boundary','blank_split_obstruction'],
    'four': ['blank_four_boundary'],
}
ROOTS = tuple(dict.fromkeys(n for group in PROFILES.values() for n in group))


def sources(base):
    old = [*verify.LOCAL, *ZONAL, *FRAME, *CAL, *NINE, *REPEAT, *DIRECTION, *READING, *EARLY, *LOCAL, *SELF, *LIFT, *SPIN]
    order = [*base.CHAPTERS, *old, *BLANK]
    require({f.stem for f in ROOT.glob('RHBlank*.lean')} - set(verify.LOCAL) == set(BLANK), 'unexpected sources')
    named, need = {}, {'RHBlankClosure'}
    for m in reversed([*old, *BLANK]):
        if m not in need:
            continue
        src = (ROOT/(m+'.lean')).read_text()
        imports = re.findall(r'^import ([\w.]+)$', src, re.M)
        require(all(d == 'Init' or d in order[:order.index(m)] for d in imports), 'import in '+m)
        need.update(imports)
        if m not in BLANK:
            continue
        decls = re.findall(r'^(?:noncomputable )?(def|inductive|abbrev|theorem) (\w+)', src, re.M)
        require([n for _, n in decls] == re.findall(r'^#print axioms (\w+)$', src, re.M),
                'missing axiom listing in '+m)
        for kind, n in decls:
            require(kind == 'theorem' or (kind,n,m) == ('def','TestAt','RHBlankTest'),
                    'unexpected declaration in '+m)
            require(n not in named, 'duplicate '+n)
            named[n] = [m, 'definition' if kind == 'def' else kind]
    require(set(BLANK) <= need, 'unreachable module')
    return [m for m in old if m in need] + list(BLANK), named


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
        driver = 'import RHBlankClosure\nimport Response\n' + audit
        # The shorter forward route does not need the old full history.
        # Replay that control separately and also corrupt the new proof.
        start = driver.index('  let some (.thmInfo original) := input[')
        end = driver.index('  let count ← record input checked', start)
        old = driver[start:end]
        require(old.count('Joint.hs_response_exists') == 1, 'unexpected control')
        new = old.replace('Joint.hs_response_exists','Joint.RH.blank_exists').replace(
            'ModularAudit.invalid','ModularAudit.invalidBlank').replace(
            'Corrupted existence proof rejected','Corrupted blank proof rejected')
        driver = driver[:end] + new + driver[end:]
        for name in ['roots', 'groups', 'audit.json']:
            require(driver.count('"'+name+'"') == 1, 'unexpected driver')
            driver = driver.replace('"'+name+'"', '"blank-'+name+'"')
        (base.BUILD/'BlankCheck.lean').write_text(driver)
        write = ns.removesuffix('RH.')+'hs_member_write'
        reference = ns.removesuffix('RH.')+'hs_response_exists'
        roots = [ns+n for n in ROOTS] + [write,reference]
        (base.BUILD/'blank-roots').write_text('\n'.join(roots))
        (base.BUILD/'blank-groups').write_text('\n'.join(
            ' '.join([label]+[ns+n for n in roots]) for label,roots in PROFILES.items()))
        cmd = base.guard.command(str(base.LEAN), [*base.FLAGS, '-R', '.', 'BlankCheck.lean'])
        require(base.guard.supervise(cmd, fd) == 0, 'local replay failed')
        return (base.BUILD/'blank-audit.json').read_bytes()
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
        'blank_output': 'sym share xu z',
        'blank_start': 'sym loop roots eq share',
        'blank_access': 'sym zero back a a',
        'blank_both': 'sym zero both ex fx',
        'blank_apart': 'sym loop ff zero both share',
        'blank_unique': 'one pf df we pw dw',
        'blank_split_boundary': '',
        'blank_split_obstruction': '',
        'blank_four_boundary': '',
        'blank_record': 's loop',
        'blank_record_iff': '',
        'blank_exists': '',
        'blank_flow': 'sym',
        'blank_geometry': '',
        'blank_finish': 'h zero col',
        'blank_frontier': 'h',
        'blank_column': '',
        'blank_across': 'sym loop run zero eq ff we fw ej fv p ft et',
        'blank_cross': 'sym loop zero both m ow back we qe wv qv ez same',
        'blank_exclude': 'sym loop zero both m ow back reach we qe wv qv eb bv',
        'blank_switch': 'zero',
        'blank_recognize': 'zero toBlank fromBlank',
        'blank_collapse': 'sym zero all fw',
        'blank_marks': 'sym loop run zero eq ff share',
        'blank_restore': 'sym loop ff roots eq share',
        'blank_pre': 'share a',
        'blank_restrict': 'share a',
        'blank_point': 'zero share',
        'blank_complete': 'sym loop ff roots eq share',
        'blank_convert': 'sym loop run ff fe eq one xu',
        'blank_same': 'sym loop run ff fe eq one',
        'blank_before': 'sym loop run ff fe eq one a',
        'blank_reverse': 'sym loop run ff fe eq h',
        'blank_fixed': 'sym loop ff roots eq',
        'blank_motion': 'sym loop ff roots eq share',
        'blank_readings': 'sym loop ff roots eq share a a a',
        'blank_inverse': 'sym loop ff roots eq share',
        'blank_recover': 'h',
        'blank_criterion': '',
        'blank_axis_zero': 'sym reach df fb miss',
        'blank_step': 'sym loop run zero eq ff share',
        'blank_scale': 'sym loop run zero eq we fw fx live',
        'blank_travel': 'sym loop run zero eq we fw step fr live',
        'blank_forget': 'xu',
        'blank_total': 'share',
        'blank_read': 'zero',
        'blank_self': 'sym zero',
        'blank_reflect': 'sym zero back a',
        'blank_hidden': 'sym zero miss ft xt',
        'blank_unseen': 'sym loop ff fe xu quiet a a',
        'blank_silent': 'sym loop ff fe zero back xu quiet',
        'blank_test': 'sym loop ff fe zero share',
    }
    require(named.get('TestAt') == ['RHBlankTest','definition'], 'missing turn test')
    require(set(expected) == set(named) - {'TestAt'}, 'missing binder check')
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
        if label not in ('comparison','existence','four'):
            require(not any('.Split.' in n or '.FieldModel.' in n or '.ClaudeModel.' in n
                            for n in reach), 'concrete model in '+label)
        if label not in ('equivalence','record','existence','comparison','four'):
            require(not names & late, 'late premise in '+label+' '+repr(names & late))
            if label not in ('recovery','column'):
                require(not names & {'DirectionTests','lift_column','lift_column_cycle','early_cycle',
                                     'local_reconstruct'}, 'later tests in '+label)
        if label in ('switch','reflection','access','step','cross','marks','point','geometry'):
            later = names & {'hs_perp_motion','Bridge','WholeReading','Slide','spin_motion',
                             'spin_canonical','spin_graph','blank_motion','spin_reach'}
            require(not later, 'motion used in '+label+' '+repr(later))
        if label in ('marks','motion','column'):
            require(not names & {'blank_switch','blank_recognize','blank_point','blank_complete',
                                 'blank_fixed','blank_reverse'},'full test used in '+label)
        if label == 'switch':
            require(not names & {'TestAt','TurnAt','LocalStep','Aligned','Paired','Match',
                                 'Origin','Reproduce','sx_quiet','self_point_iff'},
                    'geometry used in interchange')
            # Pin the entire small proof, including both compiler-generated matches.
            logic = set(('And And.casesOn And.intro And.rec Exists Exists.casesOn Exists.intro '
                         'Exists.rec False False.elim False.rec Iff Iff.intro Iff.mp Iff.mpr '
                         'Iff.symm Not Or Or.casesOn Or.inl Or.inr Or.rec').split())
            local = {ns+n for n in (*PROFILES[label], 'blank_switch.match_1', 'blank_switch.match_2')}
            require(reach == logic | local | {'Contact.A','Contact.Agree','Contact.Row'},
                    'unexpected dependency in blank interchange')
    for label,required in {
        'switch':'A Agree Row blank_switch',
        'reflection':'blank_hidden blank_silent blank_unseen blank_reflect',
        'access':'blank_both blank_apart blank_output',
        'step':'blank_axis_zero blank_step blank_unique blank_scale contact_conjugate lift_equality',
        'cross':'blank_cross blank_exclude',
        'marks':'blank_start blank_step blank_across blank_exclude blank_collapse blank_travel blank_test',
        'point':'blank_switch blank_recognize',
        'geometry':'blank_flow blank_output blank_total',
        'motion':'blank_restore spin_canonical blank_motion ir_aligned hs_turn_same',
        'inverse':'blank_restore spin_inverse',
        'extension':'blank_point blank_restore spin_same',
        'fixed':'blank_complete blank_reverse blank_same blank_convert spin_reach',
        'recovery':'blank_motion blank_point lift_column early_recover',
        'column':'blank_geometry blank_motion blank_read lift_column early_recover',
        'equivalence':'blank_finish blank_frontier blank_fixed blank_recover spin_recognition',
        'record':'blank_record blank_criterion blank_inverse blank_readings local_kernels hs_member_rule hs_member_read',
        'existence':'blank_record hs_direct_entry hs_exact_decode',
        'comparison':'blank_before blank_geometry spin_split_boundary isotropic',
        'four':'self_four_boundary spin_four_boundary blank_restore blank_switch',
    }.items():
        missing = set(required.split()) - short(label)
        require(not missing, 'missing steps in '+label+' '+repr(missing))
    require('hs_response_exists' not in short('existence'), 'old history used by new construction')
    require(not {'self_split_boundary','self_four_boundary','self_four_conflict',
                 'lift_split_boundary','lift_four_boundary','lift_four_blank',
                 'spin_split_boundary','spin_split_clash','spin_four_boundary',
                 'blank_split_boundary','blank_split_obstruction','blank_four_boundary'} & short('existence'),
            'test case in positive example')
    for label in ('comparison','four'):
        require('blank_exists' not in short(label), 'positive example used by '+label)
    lines = ['module\tkind\tname\tfirst_use\tproposition_inputs\tlocal_dependencies']
    for n,(m,k) in sorted(named.items()):
        full = ns+n
        require(full in model, 'unreachable declaration '+n)
        require(data[full][0]==k, 'kind mismatch '+n)
        scope = next((key for key in checks if full in checks[key]),'model')
        args = [var+'='+head for var,p,head,_ in props.get(full,[]) if p]
        local = sorted(key for key in named if ns+key in data[full][2])
        lines.append('\t'.join([m,k,n,scope,','.join(args) or '-',','.join(local) or '-']))
    totals = dict(checkpoint=verify.BASE, modules=len(BLANK), reachable=len(model),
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
    parser.add_argument('--refresh', action='store_true', help='replay and replace the blank ledger')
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
        require((OUT/name).read_bytes() == content, 'changed blank ledger '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes()) == raw, 'kernel ledger mismatch')
    print('Verified all',len(named),'new declarations. Checked blank interchange, perpendicularity, recovery, records and both comparison models.')
    if args.inventory:
        print('Saved results checked. No Lean process started.')


if __name__ == '__main__':
    main()

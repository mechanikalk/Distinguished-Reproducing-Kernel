"""Replay the comparison of kernel actions and the two recovered presentations."""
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
from check_cancel import CANCEL

OUT = ROOT/'verification'/'act'
ACT = tuple('RHAct'+name for name in """
Unit Transport Cell Recover Links Cubic Dual Two Agreement Selection Blank Tests
Return Faces Balance Sweep Geometry Decode Fiber Closure
""".split())
PROFILES = {
    'unit': ['act_unit', 'act_loop', 'act_opposite', 'act_orbit'],
    'transport': ['act_transport', 'act_value'],
    'independence': ['act_independent'],
    'cell': ['act_cell'],
    'recovery': ['act_criterion', 'act_total'],
    'links': ['act_two', 'act_all'],
    'cubic': ['act_cubic', 'act_pole'],
    'duality': ['act_single'],
    'rigidity': ['act_two_values'],
    'agreement': ['act_agreement', 'act_columns'],
    'two': ['act_selection'],
    'one': ['act_one_fails', 'act_with_blank'],
    'patterns': ['act_return'],
    'balance': ['act_area', 'act_sweep'],
    'geometry': ['act_geometry', 'act_decode'],
    'rival': ['act_rival', 'act_fiber'],
    'return': ['act_closed'],
    'reduced': ['act_from_box'],
    'equation': ['act_datum'],
    'record': ['act_record'],
    'existence': ['act_exists'],
}
ROOTS = tuple(dict.fromkeys(n for group in PROFILES.values() for n in group))


def sources(base):
    old = [*verify.LOCAL, *ZONAL, *FRAME, *CAL, *NINE, *REPEAT, *DIRECTION, *READING, *EARLY, *LOCAL, *SELF, *LIFT, *SPIN, *BLANK, *STEP, *CANCEL]
    order = [*base.CHAPTERS, *old, *ACT]
    require({f.stem for f in ROOT.glob('RHAct*.lean')} - set(verify.LOCAL) == set(ACT), 'unexpected sources')
    named, need = {}, {'RHActClosure'}
    for m in reversed([*old, *ACT]):
        if m not in need:
            continue
        src = (ROOT/(m+'.lean')).read_text()
        imports = re.findall(r'^import ([\w.]+)$', src, re.M)
        require(all(d == 'Init' or d in order[:order.index(m)] for d in imports), 'import in '+m)
        need.update(imports)
        if m not in ACT:
            continue
        decls = re.findall(r'^(?:noncomputable )?(def|inductive|abbrev|theorem) (\w+)', src, re.M)
        require([n for _, n in decls] == re.findall(r'^#print axioms (\w+)$', src, re.M),
                'missing axiom listing in '+m)
        for kind, n in decls:
            require(kind == 'theorem' or (kind,n,m) in {
                ('def','CellAction','RHActCell'), ('def','AreaResponse','RHActGeometry')
            }, 'unexpected declaration in '+m)
            require(n not in named, 'duplicate '+n)
            named[n] = [m, 'definition' if kind == 'def' else kind]
    require(set(ACT) <= need, 'unreachable module')
    return [m for m in old if m in need] + list(ACT), named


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
        driver = 'import RHActClosure\nimport Response\n' + audit
        # The shorter forward route does not need the old full history.
        # Replay that control separately and also corrupt the new proof.
        start = driver.index('  let some (.thmInfo original) := input[')
        end = driver.index('  let count ← record input checked', start)
        old = driver[start:end]
        require(old.count('Joint.hs_response_exists') == 1, 'unexpected control')
        new = old.replace('Joint.hs_response_exists','Joint.RH.act_exists').replace(
            'ModularAudit.invalid','ModularAudit.invalidAct').replace(
            'Corrupted existence proof rejected','Corrupted selection proof rejected')
        driver = driver[:end] + new + driver[end:]
        for name in ['roots', 'groups', 'audit.json']:
            require(driver.count('"'+name+'"') == 1, 'unexpected driver')
            driver = driver.replace('"'+name+'"', '"act-'+name+'"')
        (base.BUILD/'ActCheck.lean').write_text(driver)
        write = ns.removesuffix('RH.')+'hs_member_write'
        reference = ns.removesuffix('RH.')+'hs_response_exists'
        roots = [ns+n for n in ROOTS] + [write,reference]
        (base.BUILD/'act-roots').write_text('\n'.join(roots))
        (base.BUILD/'act-groups').write_text('\n'.join(
            ' '.join([label]+[ns+n for n in roots]) for label,roots in PROFILES.items()))
        cmd = base.guard.command(str(base.LEAN), [*base.FLAGS, '-R', '.', 'ActCheck.lean'])
        require(base.guard.supervise(cmd, fd) == 0, 'local replay failed')
        return (base.BUILD/'act-audit.json').read_bytes()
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
        'act_agreement': 's',
        'act_all': 's',
        'act_apply': 'w one ka',
        'act_area': 'w test',
        'act_blank': 's a',
        'act_cancel': 'w aa ca nz same',
        'act_cell': 's zero',
        'act_closed': 'h',
        'act_columns': 'w fa ga diff one two',
        'act_constant': 'h',
        'act_criterion': 's zero',
        'act_cubic': 's',
        'act_cubic_at': 'w k l xn xr shift',
        'act_datum': 'h',
        'act_decode': 's',
        'act_dual': 's a a',
        'act_exists': '',
        'act_extend': 'h eq',
        'act_fiber': 's',
        'act_first': 's',
        'act_flat': 's',
        'act_formula': 's',
        'act_frame': 'answer',
        'act_from_box': 'point geo',
        'act_geometry': 's',
        'act_independent': 's t zero blank',
        'act_labels': 's t d ei g a',
        'act_links': 's',
        'act_locus': 's',
        'act_loop': 's loop',
        'act_multiplier': 's d ei g zero blank a',
        'act_null': 'sym pass zero oo',
        'act_one_fails': 's',
        'act_opposite': 's',
        'act_orbit': 's',
        'act_other': 's side',
        'act_overlap': 's t shared',
        'act_pair': 'w k l xn xr shift',
        'act_pattern': 's t',
        'act_pole': 's a a',
        'act_presentation': 's side',
        'act_ratio': 'w aa ca cp',
        'act_read': 's',
        'act_reciprocal': 'w inv',
        'act_record': 's',
        'act_regular': 'w source',
        'act_return': 'h',
        'act_rival': 's same',
        'act_same_links': 's t',
        'act_select': 's',
        'act_selection': 'h',
        'act_single': 's',
        'act_sweep': 's',
        'act_test': 's',
        'act_total': 's',
        'act_transport': 's t zero blank',
        'act_two': 's',
        'act_two_values': 'w left right ij ia ib ja jb xu xv',
        'act_two_zeros': 'w total pass ij io jo xz',
        'act_unit': 's zero',
        'act_value': 's ei g zero aAxis',
        'act_with_blank': 's',
    }
    require(set(expected) == set(named)-{'CellAction','AreaResponse'}, 'missing binder check')
    for name,names in expected.items():
        actual = [v for v,p,_,_ in props[ns+name] if p]
        require(actual == names.split(), 'unexpected premises '+name+' '+repr(actual))
    def short(label):
        return {n.split('.')[-1] for n in checks[label]}
    # Check the construction separately from the proofs identifying
    # it with the historical observation and the closed formula.
    for root in ('AreaResponse','CellAction'):
        names = {n.split('.')[-1] for n in closure(root)}
        forbidden = {'datum','rax_solution','observe','hs_member','ac_shift','hs_cube',
                     'CalCompact','CalPartner','CalFirst','CalSecond','ac_compact',
                     'ac_partner','ac_recip','PlaneDet','AreaCompact','AreaPartner'}
        if root == 'CellAction':
            forbidden.update({'AreaResponse','rw_marked'})
            required = {'IntrinsicSum','Origin','am_mul'}
        else:
            forbidden.add('CellAction')
            required = {'rw_marked','ChartBack','Tilt','wa','hs_pair','am_mul'}
        require(not names & forbidden and required <= names,
                'unexpected dependencies of '+root+' '+repr(names & forbidden))
    for label, reach in checks.items():
        names = short(label)
        if label != 'existence':
            require(not any('.Split.' in n or '.FieldModel.' in n or '.ClaudeModel.' in n
                            for n in reach), 'concrete model in '+label)
        if label not in {'two','patterns','return','equation','existence'}:
            require(not {'datum','hs_exact_criterion'} & names, 'historical predicate in '+label)
        if label not in {'one','two'}:
            require(not {'act_select','act_with_blank','act_one_fails'} & names,
                    'candidate tests used in '+label)
        if label not in {'record','existence'}:
            require('hs_member' not in names, 'recording used in '+label)
        require('hs_response_exists' not in names, 'control used in '+label)
    require(not {'rax_solution','observe','CellAction','AreaResponse','CalFirst','CalSecond',
                 'hs_cube','ac_compact','ac_partner'} & short('rigidity'),
            'kernel used to compare two directional maps')
    require(not {'CellAction','AreaResponse','CalFirst','CalSecond'} & short('independence'),
            'canonical response used in proof of unit independence')
    for label,required in {
        'unit':'un_mark_norm shell_orbit hs_action_linear calibration_unique an_distinct',
        'transport':'act_labels act_multiplier hs_action_linear act_orbit',
        'independence':'act_transport act_labels act_multiplier',
        'cell':'act_independent act_unit calibration_return',
        'recovery':'act_read act_apply act_cell',
        'links':'act_opposite act_same_links act_locus',
        'cubic':'act_dual act_cubic_at act_pair act_reciprocal am_assoc',
        'duality':'act_all act_dual',
        'rigidity':'act_two_zeros ad_iff am_zero',
        'agreement':'act_two_values act_regular',
        'two':'act_select act_two_values act_agreement act_opposite act_test hs_literal_solution',
        'one':'act_one_fails act_constant act_null act_blank act_columns',
        'patterns':'act_pattern act_presentation act_flat act_overlap hs_exact_decode',
        'balance':'act_ratio act_cancel back_area back_det area_agreement am_cancel wa_unit',
        'geometry':'act_single act_sweep act_other act_first',
        'rival':'act_frame act_total act_decode act_overlap act_presentation hs_input_faces',
        'return':'act_fiber act_rival hs_exact_decode hs_exact_criterion',
        'reduced':'cancel_criterion act_fiber',
        'equation':'act_formula act_cubic act_geometry hs_exact_criterion',
        'record':'act_fiber act_formula hs_member_rule',
        'existence':'act_record hs_direct_entry hs_exact_criterion',
    }.items():
        missing = set(required.split()) - short(label)
        require(not missing, 'missing steps in '+label+' '+repr(missing))
    require(not {'cancel_obstruction','act_one_fails','act_from_box','act_datum',
                 'act_selection','act_closed'} & short('existence'), 'example used other roots')
    lines = ['module\tkind\tname\tfirst_use\tproposition_inputs\tlocal_dependencies']
    for n,(m,k) in sorted(named.items()):
        full = ns+n
        require(full in model, 'unreachable declaration '+n)
        require(data[full][0]==k, 'kind mismatch '+n)
        scope = next((key for key in checks if full in checks[key]),'model')
        args = [var+'='+head for var,p,head,_ in props.get(full,[]) if p]
        local = sorted(key for key in named if ns+key in data[full][2])
        lines.append('\t'.join([m,k,n,scope,','.join(args) or '-',','.join(local) or '-']))
    totals = dict(checkpoint=verify.BASE, modules=len(ACT), reachable=len(model),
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
    print('Verified all',len(named),'new declarations. Checked unit transport, area selection, both decoded relations and the cubic formula.')
    if args.inventory:
        print('Saved results checked. No Lean process started.')


if __name__ == '__main__':
    main()

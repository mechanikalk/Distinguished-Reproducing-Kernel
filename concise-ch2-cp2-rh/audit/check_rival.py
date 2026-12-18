"""Replay the rank and cubic selection, both readings and the two rival tests."""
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
from check_act import ACT
from check_bare import BARE

OUT = ROOT/'verification'/'rival'
RIVAL = tuple('RHRival'+name for name in """
Pivot Rank Witness Interpret Uniform Move Transport Split Model Faces Product Sum Minor Area Conflict Return Closure
""".split())
PROFILES = {
    'rank': ['rival_selection'],
    'cubic': ['rival_law'],
    'interpretation': ['rival_dimension','rival_uniform'],
    'datum': ['rival_datum'],
    'transport': ['rival_area_move', 'rival_area_same'],
    'four-product': ['rival_product','rival_sum'],
    'four-area': ['rival_area','rival_cube'],
    'four-conflict': ['rival_conflict','rival_factor'],
    'four-return': ['rival_return'],
    'four': ['rival_four'],
    'split': ['rival_split'],
    'model': ['rival_model'],
    'faces': ['rival_cell','rival_reverse'],
    'existence': ['rival_exists'],
}
ROOTS = tuple(dict.fromkeys(n for group in PROFILES.values() for n in group))


def sources(base):
    old = [*verify.LOCAL, *ZONAL, *FRAME, *CAL, *NINE, *REPEAT, *DIRECTION, *READING, *EARLY, *LOCAL, *SELF, *LIFT, *SPIN, *BLANK, *STEP, *CANCEL, *ACT, *BARE]
    order = [*base.CHAPTERS, *old, *RIVAL]
    require({f.stem for f in ROOT.glob('RHRival*.lean')} - set(verify.LOCAL) == set(RIVAL), 'unexpected sources')
    named, need = {}, {'RHRivalClosure'}
    for m in reversed([*old, *RIVAL]):
        if m not in need:
            continue
        src = (ROOT/(m+'.lean')).read_text()
        imports = re.findall(r'^import ([\w.]+)$', src, re.M)
        require(all(d == 'Init' or d in order[:order.index(m)] for d in imports), 'import in '+m)
        need.update(imports)
        if m not in RIVAL:
            continue
        decls = re.findall(r'^(?:noncomputable )?(def|inductive|abbrev|theorem) (\w+)', src, re.M)
        require([n for _, n in decls] == re.findall(r'^#print axioms (\w+)$', src, re.M),
                'missing axiom listing in '+m)
        for kind, n in decls:
            require(kind == 'theorem' or (kind,n,m) in {
                ('def','testMinor','RHRivalPivot'), ('def','testColumn','RHRivalPivot')
            }, 'unexpected declaration in '+m)
            require(n not in named, 'duplicate '+n)
            named[n] = [m, 'definition' if kind == 'def' else kind]
    require(set(RIVAL) <= need, 'unreachable module')
    return [m for m in old if m in need] + list(RIVAL), named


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
        driver = 'import RHRivalClosure\nimport Response\n' + audit
        # The shorter forward route does not need the old full history.
        # Replay that control separately and also corrupt the new proof.
        start = driver.index('  let some (.thmInfo original) := input[')
        end = driver.index('  let count ← record input checked', start)
        old = driver[start:end]
        require(old.count('Joint.hs_response_exists') == 1, 'unexpected control')
        new = old.replace('Joint.hs_response_exists','Joint.RH.rival_exists').replace(
            'ModularAudit.invalid','ModularAudit.invalidRival').replace(
            'Corrupted existence proof rejected','Corrupted kernel selection proof rejected')
        driver = driver[:end] + new + driver[end:]
        for name in ['roots', 'groups', 'audit.json']:
            require(driver.count('"'+name+'"') == 1, 'unexpected driver')
            driver = driver.replace('"'+name+'"', '"rival-'+name+'"')
        (base.BUILD/'RivalCheck.lean').write_text(driver)
        write = ns.removesuffix('RH.')+'hs_member_write'
        reference = ns.removesuffix('RH.')+'hs_response_exists'
        roots = [ns+n for n in ROOTS] + [write,reference]
        (base.BUILD/'rival-roots').write_text('\n'.join(roots))
        (base.BUILD/'rival-groups').write_text('\n'.join(
            ' '.join([label]+[ns+n for n in roots]) for label,roots in PROFILES.items()))
        cmd = base.guard.command(str(base.LEAN), [*base.FLAGS, '-R', '.', 'RivalCheck.lean'])
        require(base.guard.supervise(cmd, fd) == 0, 'local replay failed')
        return (base.BUILD/'rival-audit.json').read_bytes()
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
        'rival_add': '',
        'rival_add_move': 's t back col a',
        'rival_answer': 'live eq',
        'rival_area': '',
        'rival_area_move': 's t back col',
        'rival_area_same': 's h',
        'rival_axis': 'back col',
        'rival_blank': '',
        'rival_cancel': 'na',
        'rival_cell': 'w',
        'rival_column': '',
        'rival_column_move': 's t back col a',
        'rival_conflict': '',
        'rival_coordinate': 'xyz unit',
        'rival_cross': 'prod sum pz',
        'rival_cube': '',
        'rival_cubic': 'pair',
        'rival_datum': 'h',
        'rival_diff': '',
        'rival_dimension': 'unit basis columns answer prod sum',
        'rival_eight': 'hit live obs',
        'rival_exists': '',
        'rival_expand': '',
        'rival_factor': 'h',
        'rival_flat': '',
        'rival_four': '',
        'rival_law': 'live obs',
        'rival_linear': 'prod sum ui',
        'rival_live': '',
        'rival_loop': 'self',
        'rival_marks': 'w loop',
        'rival_minor': '',
        'rival_minor_move': 's t back col a',
        'rival_model': 'w',
        'rival_model_product': 'a',
        'rival_model_sum': 'w s',
        'rival_negate': '',
        'rival_nonzero': 'na np',
        'rival_observe': 'prod sum cols all',
        'rival_opp': '',
        'rival_origin_move': 'back col',
        'rival_paired': 's t back col p',
        'rival_pivot': 'hit live',
        'rival_probes': 's t back col',
        'rival_product': '',
        'rival_product_move': 's t back col a',
        'rival_rank': 'hit live obs',
        'rival_read_test': 'ui vj',
        'rival_residual': 'hit obs',
        'rival_return': '',
        'rival_reverse': 'w',
        'rival_rows': 's t back col',
        'rival_same': 's t back col',
        'rival_selection': 'hit live',
        'rival_side': '',
        'rival_silent': 'w',
        'rival_split': '',
        'rival_split_level': 'w',
        'rival_split_read': 'w',
        'rival_square': '',
        'rival_sum': '',
        'rival_sum_move': 's t back col',
        'rival_swap': 'back col',
        'rival_test_move': 's t back col a',
        'rival_through': 'live nx',
        'rival_two': 'pair',
        'rival_uniform': 'unit basis columns answer all prod sum',
        'rival_witness': 'live',
    }
    definitions = {'testMinor','testColumn'}
    require(set(expected) == set(named)-definitions, 'missing binder check')
    for name,names in expected.items():
        actual = [v for v,p,_,_ in props[ns+name] if p]
        require(actual == names.split(), 'unexpected premises '+name+' '+repr(actual))
    def short(label):
        return {n.split('.')[-1] for n in checks[label]}
    # Distinguish the scalar computation, the interpretation theorem,
    # the existing formal datum and the concrete existence proof.
    for label in checks:
        names = short(label)
        require('hs_response_exists' not in names, 'control used in '+label)
        if label not in {'existence','split','four'}:
            require(not {'rax_solution','observe','Complex','hs_frame_support','hs_member',
                         'bare_tables','hs_exact_criterion'} & names, 'prior solution in '+label)
        if label in {'rank','cubic','interpretation','transport','four-product',
                     'four-area','four-return','four-conflict'}:
            require(not {'datum','rw_marked','hs_cube','ac_shift','am_mul','ap_value',
                         'bare_formula'} & names, 'frame or cubic supplied to '+label)
        if label in {'rank','cubic'}:
            require(not {'ContactArea','IntrinsicSum','ContactLevel','ContactProduct'} &
                    names, 'relational premise in '+label)
    require(not {'Fld','testMinor','testColumn'} & short('transport'), 'scalar in transport')
    for label, required in {
        'rank':'rival_pivot rival_eight rival_residual rival_rank rival_cubic rival_two',
        'cubic':'rival_expand rival_through rival_witness',
        'interpretation':'rival_linear rival_cross rival_observe rival_selection rival_dimension',
        'datum':'rival_marks rival_uniform bare_formula datum rw_marked',
        'transport':'rival_axis rival_paired rival_add_move rival_product_move rival_test_move',
        'four-product':'rival_add rival_coordinate rival_product',
        'four-area':'rival_minor rival_column rival_area rival_product rival_sum rival_witness',
        'four-conflict':'rival_cube rival_square missed_pair double_injective',
        'four-return':'rival_flat rival_side rival_opp rival_area_same rival_sum_move',
        'four':'rival_conflict rival_return cancel_four bare_datum',
        'split':'rival_split_level rival_area_move rival_split_read bare_formula isotropic no_datum',
        'model':'rival_model_product rival_model_sum',
        'faces':'rival_model rival_datum rival_cell rival_silent rival_reverse',
        'existence':'rival_cell rival_reverse bare_tables hs_member_rule hs_constructed_closure',
    }.items():
        missing = set(required.split()) - short(label)
        require(not missing, 'missing steps in '+label+' '+repr(missing))
    lines = ['module\tkind\tname\tfirst_use\tproposition_inputs\tlocal_dependencies']
    for n,(m,k) in sorted(named.items()):
        full = ns+n
        require(full in model, 'unreachable declaration '+n)
        require(data[full][0]==k, 'kind mismatch '+n)
        scope = next((key for key in checks if full in checks[key]),'model')
        args = [var+'='+head for var,p,head,_ in props.get(full,[]) if p]
        local = sorted(key for key in named if ns+key in data[full][2])
        lines.append('\t'.join([m,k,n,scope,','.join(args) or '-',','.join(local) or '-']))
    totals = dict(checkpoint=verify.BASE, modules=len(RIVAL), reachable=len(model),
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
    print('Verified all',len(named),'new declarations. Checked rank, the cubic, both faces, joint return and both rival controls.')
    if args.inventory:
        print('Saved results checked. No Lean process started.')


if __name__ == '__main__':
    main()

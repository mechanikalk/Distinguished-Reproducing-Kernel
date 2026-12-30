"""Replay the local comparison, both directions of the datum and the selected equation."""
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
from check_rival import RIVAL

OUT = ROOT/'verification'/'shear'
SHEAR = tuple('RHShear'+name for name in """
Product Test Identity Opposite Rank Diagonal Cycle Invariance Criterion Cubic Tables Datum Selection Scale Units Controls Closure
""".split())
PROFILES = {
    'product': ['shear_product'],
    'probe': ['shear_available', 'shear_only'],
    'opposite': ['shear_opposite', 'shear_kernel'],
    'pin': ['shear_pin'],
    'rank': ['shear_rank'],
    'isotropic': ['shear_isotropic'],
    'cycle': ['shear_cycle', 'shear_point_cycle'],
    'adjoints': ['shear_adjoints'],
    'direction': ['shear_direction'],
    'invariance': ['shear_invariant'],
    'supply': ['shear_supply'],
    'input': ['shear_input'],
    'datum': ['shear_datum'],
    'return': ['shear_return'],
    'necessity': ['shear_needed'],
    'criterion': ['shear_equivalences'],
    'cubic': ['shear_cubic'],
    'tables': ['shear_tables'],
    'selection': ['shear_selection'],
    'observation': ['shear_equation'],
    'scales': ['shear_parameters'],
    'units': ['shear_units'],
    'four': ['shear_four'],
    'split': ['shear_split'],
    'existence': ['shear_exists'],
}
ROOTS = tuple(dict.fromkeys(n for group in PROFILES.values() for n in group))


def sources(base):
    old = [*verify.LOCAL, *ZONAL, *FRAME, *CAL, *NINE, *REPEAT, *DIRECTION, *READING, *EARLY, *LOCAL, *SELF, *LIFT, *SPIN, *BLANK, *STEP, *CANCEL, *ACT, *BARE, *RIVAL]
    order = [*base.CHAPTERS, *old, *SHEAR]
    require({f.stem for f in ROOT.glob('RHShear*.lean')} - set(verify.LOCAL) == set(SHEAR), 'unexpected sources')
    named, need = {}, {'RHShearClosure'}
    for m in reversed([*old, *SHEAR]):
        if m not in need:
            continue
        src = (ROOT/(m+'.lean')).read_text()
        imports = re.findall(r'^import ([\w.]+)$', src, re.M)
        require(all(d == 'Init' or d in order[:order.index(m)] for d in imports), 'import in '+m)
        need.update(imports)
        if m not in SHEAR:
            continue
        decls = re.findall(r'^(?:noncomputable )?(def|inductive|abbrev|theorem) (\w+)', src, re.M)
        require([n for _, n in decls] == re.findall(r'^#print axioms (\w+)$', src, re.M),
                'missing axiom listing in '+m)
        for kind, n in decls:
            require(kind == 'theorem', 'unexpected declaration in '+m)
            require(n not in named, 'duplicate '+n)
            named[n] = [m, 'definition' if kind == 'def' else kind]
    require(set(SHEAR) <= need, 'unreachable module')
    return [m for m in old if m in need] + list(SHEAR), named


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
        driver = 'import RHShearClosure\nimport Response\n' + audit
        # The shorter forward route does not need the old full history.
        # Replay that control separately and also corrupt the new proof.
        start = driver.index('  let some (.thmInfo original) := input[')
        end = driver.index('  let count ← record input checked', start)
        old = driver[start:end]
        require(old.count('Joint.hs_response_exists') == 1, 'unexpected control')
        new = old.replace('Joint.hs_response_exists','Joint.RH.shear_exists').replace(
            'ModularAudit.invalid','ModularAudit.invalidShear').replace(
            'Corrupted existence proof rejected','Corrupted kernel selection proof rejected')
        driver = driver[:end] + new + driver[end:]
        for name in ['roots', 'groups', 'audit.json']:
            require(driver.count('"'+name+'"') == 1, 'unexpected driver')
            driver = driver.replace('"'+name+'"', '"shear-'+name+'"')
        (base.BUILD/'ShearCheck.lean').write_text(driver)
        write = ns.removesuffix('RH.')+'hs_member_write'
        reference = ns.removesuffix('RH.')+'hs_response_exists'
        roots = [ns+n for n in ROOTS] + [write,reference]
        (base.BUILD/'shear-roots').write_text('\n'.join(roots))
        (base.BUILD/'shear-groups').write_text('\n'.join(
            ' '.join([label]+[ns+n for n in roots]) for label,roots in PROFILES.items()))
        cmd = base.guard.command(str(base.LEAN), [*base.FLAGS, '-R', '.', 'ShearCheck.lean'])
        require(base.guard.supervise(cmd, fd) == 0, 'local replay failed')
        return (base.BUILD/'shear-audit.json').read_bytes()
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
        'shear_actions': 's loop',
        'shear_adjoints': 'joint side',
        'shear_all': 'w loop',
        'shear_available': 'sym loop whole zero ef fo ff law',
        'shear_blank': 'zero',
        'shear_cancel': 'w stable unit read only',
        'shear_column': 'sym loop whole zero ef fo ff probe fr',
        'shear_common': 'joint',
        'shear_comparison': 'w loop rot fe',
        'shear_cubic': 'joint side',
        'shear_cycle': 'common off',
        'shear_datum': '',
        'shear_direction': 'joint side',
        'shear_embed': 'probe sum',
        'shear_equation': 'h',
        'shear_equivalences': 'joint',
        'shear_exists': '',
        'shear_faces': 's loop',
        'shear_factor': 'w loop rot fe base',
        'shear_fibre': 'sym loop whole zero ef fo ff law fx',
        'shear_four': '',
        'shear_hit': 'sym loop whole zero off xy',
        'shear_identity': 'sym loop whole zero ef fo ff probe fr',
        'shear_input': 'h',
        'shear_invariant': 'w loop rot fe ui vj',
        'shear_isotropic': 'sym loop zero rot fe run cover rev xe read',
        'shear_iteration': 'w loop',
        'shear_kernel': 'sym loop whole zero ef fo ff law ue uf',
        'shear_match': 'sym loop read pair ux eb',
        'shear_miss': 'sym zero quiet',
        'shear_needed': 'tests',
        'shear_off': 'sym zero fo ff',
        'shear_only': 'sym loop whole zero ef fo ff law hit',
        'shear_opposite': 'sym loop whole zero ef fo ff law',
        'shear_parameters': 'w ee be',
        'shear_pin': 'sym loop whole zero ef fo ff law xe fx',
        'shear_point_cycle': 'common point',
        'shear_positive': 'sym loop whole zero off uk vl ul h',
        'shear_product': 'sym loop run zero off read',
        'shear_rank': 'sym loop whole rot fe law',
        'shear_return': '',
        'shear_same': 'a b',
        'shear_selection': 'h',
        'shear_shared': 's t',
        'shear_sign': 'w loop a a',
        'shear_split': '',
        'shear_split_all': 'w',
        'shear_still': 'sym zero ef probe xf',
        'shear_supply': 'w loop',
        'shear_tables': 'joint side',
        'shear_transfer': 'w side',
        'shear_transverse': 'sym loop zero rot fe run cover live silent',
        'shear_unit': 'sym loop whole zero off xy a',
        'shear_units': 'h',
        'shear_zero': 'sym neutral s',
    }
    definitions = set()
    require(set(expected) == set(named)-definitions, 'missing binder check')
    for name,names in expected.items():
        actual = [v for v,p,_,_ in props[ns+name] if p]
        require(actual == names.split(), 'unexpected premises '+name+' '+repr(actual))
    def short(label):
        return {n.split('.')[-1] for n in checks[label]}
    # Separate the proofs of the geometric conditions from the proof of the cubic.
    for label in checks:
        names = short(label)
        require('hs_response_exists' not in names, 'control used in '+label)
        if label not in {'four','split','existence'}:
            require(not {'Fld','hs_direct_datum','hs_constructed_closure'} & names,
                    'concrete model used in '+label)
    early = ['product','probe','opposite','pin','rank','isotropic','cycle','adjoints','direction']
    for label in early:
        require(not {'rw_marked','ap_value','hs_frame_supply','datum','bare_column'} & short(label),
                'later geometry used in '+label)
    for label in early + ['invariance','supply','input','datum','return','necessity']:
        require(not {'bare_power','bare_formula','hs_cube','ac_shift','ac_compact','ac_partner',
                     'rax_solution','rgc_eval','rgc_partner','observe'} & short(label),
                'selected formula used in '+label)
    require(not {'rax_solution','observe','ac_compact','ac_partner','datum','rgc_eval'} &
            short('cubic'), 'solution used in geometric cubic proof')
    require(not {'datum','rgc_eval','rgc_partner'} & short('tables'), 'unexpected input in tables')
    require('shear_rank' not in short('input'), 'reverse implication in input')
    for label, required in {
        'product':'shear_match ContactProduct',
        'probe':'shear_identity shear_column shear_only',
        'opposite':'shear_available shear_kernel shear_opposite',
        'pin':'shear_opposite shear_kernel shear_only',
        'rank':'shear_fibre shear_pin local_separate',
        'isotropic':'shear_transverse early_diag_silent',
        'cycle':'shear_isotropic shear_cycle shear_point_cycle',
        'adjoints':'shear_common shear_rank early_joint',
        'direction':'shear_rank shear_cycle shear_point_cycle early_recover',
        'invariance':'shear_factor tilt_area bare_probes',
        'supply':'shear_comparison shear_invariant raw_path',
        'input':'datum rw_comparison shear_transfer shear_supply shear_sign',
        'datum':'shear_direction shear_input contact_chart',
        'return':'shear_datum bare_opposite',
        'necessity':'shear_supply shear_sign self_point',
        'criterion':'shear_direction shear_needed early_solution',
        'cubic':'bare_power shear_direction shear_iteration shear_all',
        'tables':'shear_actions shear_iteration act_all act_dual',
        'selection':'datum shear_input shear_cubic shear_tables shear_shared shear_faces',
        'observation':'shear_selection hs_exact_equations observe',
        'scales':'shear_cancel hs_exact_factor rax_degree rd_terminal_iff',
        'units':'shear_parameters shear_selection act_orbit act_opposite hs_exact_four_parameters',
        'four':'shear_rank no_pair_separates self_four_boundary',
        'split':'shear_isotropic shear_split_all rival_minor_move split_diagonal',
        'existence':'hs_direct_datum shear_equation shear_return shear_units hs_member_rule',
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
    totals = dict(checkpoint=verify.BASE, modules=len(SHEAR), reachable=len(model),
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
    print('Verified all',len(named),'new declarations. Checked shear, rank, cycle, both directions of the datum, both faces and both controls.')
    if args.inventory:
        print('Saved results checked. No Lean process started.')


if __name__ == '__main__':
    main()

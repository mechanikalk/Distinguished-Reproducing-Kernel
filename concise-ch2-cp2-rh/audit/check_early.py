"""Replay the recovered arithmetic, adjoints and placement from the contact tests."""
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

OUT = ROOT/'verification'/'early'
EARLY = tuple('RHEarly'+name for name in """
Adjoint Corner Rigid Action ConjMove Phase Inverse Slide
NormalizePoint Product ConjPoint Unique Times ConjShift Add Separation
AddLaws ConjSquare AddChart AddComm ConjAdd Cross ConjPeriod ConjSilent
AddDistribute CrossComm ConjRead ConjTest Ray AddRoots Sum ConjNorm
PairMove Across AddSkew Period Probe ConjRealize PairHit Independent
AddFixed NormalizePair Intrinsic PairLinear Basis Norm Laws Normalize
Group Balance Scale Expansion Change Placement Return Cycle
Operator Adjoints Opposite Criterion Joint
Closure
""".split())
PROFILES = {
    'adjoint': ['early_star_iff'],
    'multiplication': ['early_product','early_reciprocal','early_assoc'],
    'preparation': ['early_prepare','early_unique'],
    'addition': ['early_abelian','early_sum_inverse'],
    'scalars': ['early_star_product','axis_sum_distrib','early_conj_add','axis_row_decide'],
    'period': ['early_period','early_growth','early_four_turns'],
    'corner': ['early_corner_iff'],
    'skew_root': ['axis_skew_root','axis_no_fixed_root'],
    'diagonal': ['early_balance'],
    'group': ['early_group_of_diagonal'],
    'normalization': ['early_unitize'],
    'linearity': ['early_linear'],
    'placement': ['early_placement'],
    'forward': ['early_recover'],
    'alternatives': ['early_alternatives'],
    'identity': ['early_half','early_fourth'],
    'adjoints': ['early_skew','early_self','early_operator_linear'],
    'opposite': ['early_opposite','early_pair_turn'],
    'joint': ['early_joint'],
    'comparison': ['axis_sum_iff'],
    'criterion': ['early_solution'],
    'existence': ['early_model'],
}
ROOTS = tuple(dict.fromkeys(n for group in PROFILES.values() for n in group))


def sources(base):
    old = [*verify.LOCAL, *ZONAL, *FRAME, *CAL, *NINE, *REPEAT, *DIRECTION, *READING]
    order = [*base.CHAPTERS, *old, *EARLY]
    require({f.stem for f in ROOT.glob('RHEarly*.lean')} - set(verify.LOCAL) == set(EARLY), 'unexpected sources')
    named, need = {}, {'RHEarlyClosure'}
    for m in reversed([*old, *EARLY]):
        if m not in need:
            continue
        src = (ROOT/(m+'.lean')).read_text()
        imports = re.findall(r'^import ([\w.]+)$', src, re.M)
        require(all(d == 'Init' or d in order[:order.index(m)] for d in imports), 'import in '+m)
        need.update(imports)
        if m not in EARLY:
            continue
        decls = re.findall(r'^(?:noncomputable )?(def|inductive|abbrev|theorem) (\w+)', src, re.M)
        require([n for _, n in decls] == re.findall(r'^#print axioms (\w+)$', src, re.M),
                'missing axiom listing in '+m)
        for kind, n in decls:
            require(n not in named, 'duplicate '+n)
            named[n] = [m, 'definition' if kind in ('abbrev','def') else kind]
    require(set(EARLY) <= need, 'unreachable module')
    return [m for m in old if m in need] + list(EARLY), named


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
        driver = 'import RHEarlyClosure\n' + audit
        for name in ['roots', 'groups', 'audit.json']:
            require(driver.count('"'+name+'"') == 1, 'unexpected driver')
            driver = driver.replace('"'+name+'"', '"early-'+name+'"')
        (base.BUILD/'EarlyCheck.lean').write_text(driver)
        write = ns.removesuffix('RH.')+'hs_member_write'
        roots = [ns+n for n in ROOTS] + [write]
        (base.BUILD/'early-roots').write_text('\n'.join(roots))
        (base.BUILD/'early-groups').write_text('\n'.join(
            ' '.join([label]+[ns+n for n in roots]) for label,roots in PROFILES.items()))
        cmd = base.guard.command(str(base.LEAN), [*base.FLAGS, '-R', '.', 'EarlyCheck.lean'])
        require(base.guard.supervise(cmd, fd) == 0, 'early replay failed')
        return (base.BUILD/'early-audit.json').read_bytes()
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
    for name, expected in {
        'early_model': [], 'early_criterion': [], 'early_solution': [],
        'early_alternatives': ['and'], 'early_joint': ['and','exists']
    }.items():
        actual = [t for _,p,t,_ in props[ns+name] if p]
        require([t.lower() for t in actual] == expected,
                'unexpected proposition input '+name+' '+repr(actual))

    common = 'sym loop whole tr fe ej jj quiet both m fy ye'
    frame = 'sym loop zero rot fe whole cover both slide oe'
    cycle = frame + ' p ei step nb be ne'
    for name, names in {
        'early_prepare': common, 'early_recover': common+' sep move',
        'early_placement': frame+' diag xe', 'early_transport': frame+' diag a',  # a is the contact in the final implication
        'early_skew': cycle+' xu yv uy xv', 'early_self': cycle+' xu ur yv vs',
        'early_half': cycle+' xy yz', 'early_joint': 'common turn',
        'early_cycle': frame, 'early_balance': frame,
    }.items():
        actual = [v for v,p,_,_ in props[ns+name] if p]
        require(actual == names.split(), 'unexpected premises '+name+' '+repr(actual))

    def short(reach):
        return {n.split('.')[-1] for n in reach}

    late = {'rax_solution','ac_compact','ac_partner','CalFirst','CalSecond','RecoverFirst',
            'RecoverSecond','hs_exact_equations','rd_height','hs_response_exists','datum',
            'rgc_eval','rgc_partner','rw_marked','hs_frame_input','hs_frame_base',
            'ap_value','CalValue','contact_place','contact_chart','contact_frame',
            'contact_criterion','contact_direction_iff','raw_diagonal','an_quarter','an_group',
            'hs_frame_restore','hs_frame_supply','rs_turns'}
    for label in checks:
        reach = short(checks[label])
        if label not in ('comparison','criterion','existence'):
            require(not reach & late, 'late dependency in '+label+repr(reach & late))
            require('DirectionTests' not in reach or label == 'forward',
                    'geometric test in '+label)
            require('early_placement' not in reach or label in ('placement','forward'),
                    'placement dependency in '+label)
            require(not any('.FieldModel.' in n or '.ClaudeModel.' in n for n in checks[label]),
                    'example dependency in '+label)
        if label in ('adjoint','multiplication'):
            block = {'Slide','hs_perp_motion','IntrinsicSum','ProbeSum','AxisSum','WholeReading'}
            require(not reach & block, 'later hypotheses in '+label+repr(reach & block))
        if label in ('addition','scalars','period','corner','preparation'):
            require('early_phase' not in reach and 'early_balance' not in reach,
                    'phase used in '+label)
    require({'early_no_norm','early_interchange','early_phase','axis_no_fixed_root'} <=
            short(checks['diagonal']), 'missing simultaneous conditions')
    require({'early_unitize','axis_normalize','axis_one_norm','early_synthesis',
             'early_expansion','early_basis_separate','early_change','early_linear'} <=
            short(checks['placement']), 'missing normalization or basis change')
    require({'early_transport','early_balance','early_prepare','early_placement','DirectionTests'} <=
            short(checks['forward']), 'missing geometric recovery')
    require({'early_half','early_skew','early_self','early_opposite','early_operator_linear'} <=
            short(checks['joint']), 'incomplete operator proof')
    require({'hs_response_exists','early_solution','early_joint','early_recover'} <=
            short(checks['existence']), 'missing constructed instance or record')
    require('hs_response_exists' not in short(checks['criterion']), 'example used in criterion')
    lines = ['module\tkind\tname\tfirst_use\tproposition_inputs\tlocal_dependencies']
    for n,(m,k) in sorted(named.items()):
        full = ns+n
        require(full in model, 'unreachable declaration '+n)
        require(data[full][0]==k, 'kind mismatch '+n)
        scope = next((key for key in checks if full in checks[key]),'model')
        args = [var+'='+head for var,p,head,_ in props.get(full,[]) if p]
        local = sorted(key for key in named if ns+key in data[full][2])
        lines.append('\t'.join([m,k,n,scope,','.join(args) or '-',','.join(local) or '-']))
    totals = dict(checkpoint=verify.BASE, modules=len(EARLY), reachable=len(model),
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
    parser.add_argument('--refresh', action='store_true', help='replay and replace the placement ledger')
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
        require((OUT/name).read_bytes() == content, 'changed placement ledger '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes()) == raw, 'kernel ledger mismatch')
    print('Verified all',len(named),'new declarations. Checked arithmetic, adjoints, placement and the hypothesis inventory.')
    if args.inventory:
        print('Saved results checked. No Lean process started.')


if __name__ == '__main__':
    main()

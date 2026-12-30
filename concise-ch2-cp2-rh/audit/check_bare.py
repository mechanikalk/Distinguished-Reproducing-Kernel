"""Replay the direct contact construction and recovery of the two relations."""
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

OUT = ROOT/'verification'/'bare'
BARE = tuple('RHBare'+name for name in """
Input Product Column Minor Probes Balance Power Level Formula Read Return Fixed Recovery Tables Closure
""".split())
PROFILES = {
    'product': ['bare_product'],
    'column': ['bare_column'],
    'minor': ['bare_minor', 'bare_probes'],
    'scale': ['bare_scale'],
    'power': ['bare_power', 'bare_total', 'bare_cubic'],
    'level': ['bare_stable', 'bare_transfer'],
    'formula': ['bare_formula'],
    'direct': ['bare_datum'],
    'read': ['bare_readback'],
    'return': ['bare_return'],
    'candidate': ['bare_decide', 'bare_both'],
    'fixed': ['bare_fixed', 'bare_shared'],
    'recovery': ['bare_recovery', 'bare_restore'],
    'comparison': ['bare_compare'],
    'tables': ['bare_tables'],
    'record': ['bare_record'],
    'existence': ['bare_exists'],
}
ROOTS = tuple(dict.fromkeys(n for group in PROFILES.values() for n in group))


def sources(base):
    old = [*verify.LOCAL, *ZONAL, *FRAME, *CAL, *NINE, *REPEAT, *DIRECTION, *READING, *EARLY, *LOCAL, *SELF, *LIFT, *SPIN, *BLANK, *STEP, *CANCEL, *ACT]
    order = [*base.CHAPTERS, *old, *BARE]
    require({f.stem for f in ROOT.glob('RHBare*.lean')} - set(verify.LOCAL) == set(BARE), 'unexpected sources')
    named, need = {}, {'RHBareClosure'}
    direct = {'RHBareRecovery'}
    for m in reversed([*old, *BARE]):
        if m not in need:
            continue
        src = (ROOT/(m+'.lean')).read_text()
        imports = re.findall(r'^import ([\w.]+)$', src, re.M)
        require(all(d == 'Init' or d in order[:order.index(m)] for d in imports), 'import in '+m)
        need.update(imports)
        if m in direct:
            direct.update(imports)
        if m not in BARE:
            continue
        if m == 'RHBareInput':
            require(imports == ['Foundations','RHRepeatReading'], 'contact inputs changed')
        decls = re.findall(r'^(?:noncomputable )?(def|inductive|abbrev|theorem) (\w+)', src, re.M)
        require([n for _, n in decls] == re.findall(r'^#print axioms (\w+)$', src, re.M),
                'missing axiom listing in '+m)
        for kind, n in decls:
            require(kind == 'theorem' or (kind,n,m) in {
                ('def','ContactProduct','RHBareInput'), ('def','ContactColumn','RHBareInput'),
                ('def','ContactMinor','RHBareInput'), ('def','ContactArea','RHBareInput'),
                ('def','ContactLevel','RHBareInput')
            }, 'unexpected declaration in '+m)
            require(n not in named, 'duplicate '+n)
            named[n] = [m, 'definition' if kind == 'def' else kind]
    require(not direct & set(ACT), 'earlier action imports in recovery')
    require(set(BARE)-{'RHBareTables','RHBareClosure'} <= direct, 'unused direct module')
    require(set(BARE) <= need, 'unreachable module')
    return [m for m in old if m in need] + list(BARE), named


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
        driver = 'import RHBareClosure\nimport Response\n' + audit
        # The shorter forward route does not need the old full history.
        # Replay that control separately and also corrupt the new proof.
        start = driver.index('  let some (.thmInfo original) := input[')
        end = driver.index('  let count ← record input checked', start)
        old = driver[start:end]
        require(old.count('Joint.hs_response_exists') == 1, 'unexpected control')
        new = old.replace('Joint.hs_response_exists','Joint.RH.bare_exists').replace(
            'ModularAudit.invalid','ModularAudit.invalidBare').replace(
            'Corrupted existence proof rejected','Corrupted contact proof rejected')
        driver = driver[:end] + new + driver[end:]
        for name in ['roots', 'groups', 'audit.json']:
            require(driver.count('"'+name+'"') == 1, 'unexpected driver')
            driver = driver.replace('"'+name+'"', '"bare-'+name+'"')
        (base.BUILD/'BareCheck.lean').write_text(driver)
        write = ns.removesuffix('RH.')+'hs_member_write'
        reference = ns.removesuffix('RH.')+'hs_response_exists'
        roots = [ns+n for n in ROOTS] + [write,reference]
        (base.BUILD/'bare-roots').write_text('\n'.join(roots))
        (base.BUILD/'bare-groups').write_text('\n'.join(
            ' '.join([label]+[ns+n for n in roots]) for label,roots in PROFILES.items()))
        cmd = base.guard.command(str(base.LEAN), [*base.FLAGS, '-R', '.', 'BareCheck.lean'])
        require(base.guard.supervise(cmd, fd) == 0, 'local replay failed')
        return (base.BUILD/'bare-audit.json').read_bytes()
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
        'bare_all': 'w loop base cube cp a a',
        'bare_basic': 'w loop uv',
        'bare_both': 'same',
        'bare_cancel': 'w loop base cube hit',
        'bare_change': 'w pin side',
        'bare_column': 'w loop',
        'bare_combine': 'w ek fk xe xf xk',
        'bare_compare': 's',
        'bare_constant': 'w xr rc',
        'bare_cubic': 'w loop',
        'bare_datum': 'h',
        'bare_decide': 'hit',
        'bare_exists': '',
        'bare_factor': 'w loop xy pair ux pv uy',
        'bare_fixed': 'h',
        'bare_formula': 'w',
        'bare_level': 'w',
        'bare_minor': 'w loop uk ul vk vl minor',
        'bare_opposite': 'w d',
        'bare_power': 'w loop base cube',
        'bare_preserve': 'w pin side',
        'bare_probes': 'w loop',
        'bare_product': 'w loop xy',
        'bare_read': 'w',
        'bare_readback': 'w',
        'bare_record': '',
        'bare_recovery': 'h',
        'bare_restore': 'h',
        'bare_return': 'h',
        'bare_sample': 'w loop all',
        'bare_scale': 'w loop base cube ui vj',
        'bare_shared': 'h same',
        'bare_shift': 'w loop base',
        'bare_stable': 'w',
        'bare_tables': 'h',
        'bare_tilt': 'w loop',
        'bare_total': 'w loop',
        'bare_transfer': 'w side',
        'bare_witness': 'w loop xy pz zt',
    }
    definitions = {'ContactLevel','ContactProduct','ContactColumn','ContactMinor','ContactArea'}
    require(set(expected) == set(named)-definitions, 'missing binder check')
    for name,names in expected.items():
        actual = [v for v,p,_,_ in props[ns+name] if p]
        require(actual == names.split(), 'unexpected premises '+name+' '+repr(actual))
    def short(label):
        return {n.split('.')[-1] for n in checks[label]}
    # Exact dependency set for the output predicate, including types.
    # These are the five predicates, logic, rows, directions, paired
    # changes, blanks and the existing relational sum construction.
    logic = 'And And.intro Eq Eq.refl Exists Exists.intro False Iff Iff.intro Not Or Or.inl Or.inr'
    allowed = set(logic.split()) | {ns+n for n in definitions}
    for prefix, symbols in {
        'Contact.':'A Motion Paired Row',
        'Concise.NativeIncidencePlane.':'Origin Radial Same',
        'Concise.NativeIncidenceDiagram.LocalBook.Profile.':'ProbeSum ProbeSum.mk IntrinsicSum'
    }.items():
        allowed.update(prefix+n for n in symbols.split())
    actual = closure('ContactLevel') | closure('ContactArea')
    require(actual == allowed, 'unexpected contact definition dependencies '+repr(actual ^ allowed))
    for label, reach in checks.items():
        names = short(label)
        if label != 'existence':
            require(not any('.Split.' in n or '.FieldModel.' in n or '.ClaudeModel.' in n
                            for n in reach), 'concrete model in '+label)
        if label not in {'comparison','tables','record','existence'}:
            blocked = {'rax_solution','au_solution','au_fixed','observe','hs_exact_criterion',
                       'hs_literal_solution','hs_input_faces','hs_direct_entry','CellAction',
                       'AreaResponse','CalCompact','CalPartner','CalFirst','CalSecond',
                       'ac_compact','ac_partner','ac_recip','AreaCompact','AreaPartner'}
            require(not names & blocked, 'prior selection in '+label+' '+repr(names & blocked))
            old = {n for n in names if n.startswith('act_')}
            require(not old, 'other action lemmas in '+label+' '+repr(old))
        if label in {'product','column','minor','scale','power','level','formula','read','candidate'}:
            require('datum' not in names, 'datum in local proof '+label)
        if label not in {'record','existence'}:
            require('hs_member' not in names, 'recording used in '+label)
        require('hs_response_exists' not in names, 'control used in '+label)
    require(not {'rw_marked','ap_value','am_mul','hs_pair','hs_cube','wa','ChartBack'} &
            short('candidate'), 'frame in rival contact test')
    require(not {'hs_cube','ac_shift','PlaneDet','ChartBack','wa'} & short('product'),
            'chart used in contact product')
    for label,required in {
        'product':'bare_factor bare_witness ap_contact ap_linear am_cancel',
        'column':'bare_shift bare_tilt bare_product ad_right',
        'minor':'bare_product bare_combine hp_two am_compose',
        'scale':'bare_probes bare_column back_area am_assoc',
        'power':'bare_sample bare_all bare_cancel bare_scale bare_basic',
        'level':'bare_level un_level hs_flip_marked',
        'formula':'bare_transfer bare_cubic bare_level bare_total',
        'direct':'bare_formula rw_comparison op_prior',
        'read':'bare_read bare_constant bare_opposite an_flip ac_contacts',
        'return':'bare_change bare_transfer bare_readback bare_preserve',
        'candidate':'ContactProduct IntrinsicSum',
        'fixed':'bare_decide bare_both bare_datum bare_fixed bare_return',
        'recovery':'bare_shared bare_fixed bare_recovery bare_transfer',
        'comparison':'bare_formula act_formula',
        'tables':'bare_compare act_geometry hs_exact_criterion',
        'record':'bare_datum bare_recovery bare_tables hs_member_rule hs_member_read',
        'existence':'bare_record hs_direct_datum',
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
    totals = dict(checkpoint=verify.BASE, modules=len(BARE), reachable=len(model),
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
    print('Verified all',len(named),'new declarations. Checked contact products, column and area transport, cubic, exact return and recovery.')
    if args.inventory:
        print('Saved results checked. No Lean process started.')


if __name__ == '__main__':
    main()

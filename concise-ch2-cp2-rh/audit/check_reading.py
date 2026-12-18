"""Check same-unit return and the obstruction to inferring placement."""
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

OUT = ROOT/'verification'/'reading'
READING = tuple('RHReading'+name for name in """
Raw Echo Match Axis Return Unit Pair Geometry Small Blank Decide
SplitPlane SplitMotion Split SplitTotal SplitMarks Failure Closure
""".split())
PROFILES = {
    'input': ['WholeReading'],
    'fixed': ['raw_reproduce'],
    'axis': ['raw_axis_total'],
    'return': ['raw_return'],
    'whole': ['raw_whole'],
    'unit': ['raw_contact','raw_projection','raw_unique'],
    'reversal': ['raw_involution','raw_detect_turn'],
    'blank': ['reading_blank'],
    'decision': ['reading_direction_tests','reading_double_at'],
    'pairing': ['raw_pair'],
    'criterion': ['raw_criterion'],
    'diagonal': ['raw_diagonal'],
    'asymmetry': ['raw_asymmetry'],
    'record': ['raw_record'],
    'existence': ['raw_model'],
    'bilinear': ['Split.raw','split_whole'],
    'growth': ['Split.growth'],
    'failure': ['split_obstruction','Split.no_solution'],
}
ROOTS = ('raw_model','raw_criterion','reading_direction_tests','reading_double_at',
         'split_obstruction','Split.raw','Split.growth','Split.no_solution')


def sources(base):
    old = [*verify.LOCAL, *ZONAL, *FRAME, *CAL, *NINE, *REPEAT, *DIRECTION]
    order = [*base.CHAPTERS, *old, *READING]
    require({f.stem for f in ROOT.glob('RHReading*.lean')} - set(verify.LOCAL) == set(READING), 'unexpected sources')
    named, need = {}, {'RHReadingClosure'}
    for m in reversed([*old, *READING]):
        if m not in need:
            continue
        src = (ROOT/(m+'.lean')).read_text()
        imports = re.findall(r'^import ([\w.]+)$', src, re.M)
        require(all(d == 'Init' or d in order[:order.index(m)] for d in imports), 'import in '+m)
        need.update(imports)
        if m not in READING:
            continue
        decls = re.findall(r'^(?:noncomputable )?(def|inductive|abbrev|theorem) (\w+)', src, re.M)
        require([n for _, n in decls] == re.findall(r'^#print axioms (\w+)$', src, re.M),
                'missing axiom listing in '+m)
        for kind, n in decls:
            if m.startswith('RHReadingSplit'):
                n = 'Split.' + n
            require(n not in named, 'duplicate '+n)
            named[n] = [m, 'definition' if kind in ('abbrev','def') else kind]
    require(set(READING) <= need, 'unreachable module')
    return [m for m in old if m in need] + list(READING), named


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
        driver = 'import RHReadingClosure\n' + audit
        for name in ['roots', 'groups', 'audit.json']:
            require(driver.count('"'+name+'"') == 1, 'unexpected driver')
            driver = driver.replace('"'+name+'"', '"reading-'+name+'"')
        (base.BUILD/'ReadingCheck.lean').write_text(driver)
        write = ns.removesuffix('RH.')+'hs_member_write'
        roots = [ns+n for n in ROOTS] + [write]
        (base.BUILD/'reading-roots').write_text('\n'.join(roots))
        (base.BUILD/'reading-groups').write_text('\n'.join(
            ' '.join([label]+[ns+n for n in roots]) for label,roots in PROFILES.items()))
        cmd = base.guard.command(str(base.LEAN), [*base.FLAGS, '-R', '.', 'ReadingCheck.lean'])
        require(base.guard.supervise(cmd, fd) == 0, 'reading replay failed')
        return (base.BUILD/'reading-audit.json').read_bytes()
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
    unit = ['forall', 'other']
    for name, expected in {
        'raw_whole': unit, 'raw_return': unit, 'raw_reproduce': unit,
        'raw_contact': unit+[ns+'WholeReading'], 'raw_projection': unit+[ns+'WholeReading'],
        'raw_involution': unit+['Contact.Reproduce','Contact.A'],
        'raw_unique': unit+['Contact.Reproduce',ns+'RawRead',ns+'RawRead'],
        'raw_detect_turn': ['other','Contact.Paired','other','other','Not'],
        'raw_diagonal': [ns+'DirectionTests',ns+'RawRead'],
        'reading_blank': unit+[ns.removesuffix('RH.')+'hs_perp_motion','other','Contact.Reproduce',
                               'forall',ns+'ContactForward','other','other'],
        'raw_model': [], 'raw_criterion': [], 'reading_direction_tests': [],
        'raw_record': [ns+'DirectionTests'], 'raw_complete': [ns+'DirectionTests'],
        'raw_asymmetry': [ns+'DirectionTests'],
        'split_obstruction': [], 'split_whole': [], 'split_diagonal': [],
        'Split.raw': [], 'Split.growth': [], 'Split.no_mark': [], 'Split.no_datum': [],
    }.items():
        actual = [t for _,p,t,_ in props[ns+name] if p]
        require(actual == expected, 'unexpected proposition input '+name+' '+repr(actual))

    def short(reach):
        return {n.split('.')[-1] for n in reach}

    late = {'rax_solution','ac_compact','ac_partner','CalFirst','CalSecond','RecoverFirst',
            'RecoverSecond','hs_exact_equations','rd_height','hs_response_exists','datum',
            'rgc_eval','rgc_partner'}
    chart = {'rw_marked','hs_frame_input','IntrinsicSum','ProbeSum','am_mul','ap_value','CalValue'}
    early = ('input','fixed','axis','return','whole','unit','reversal','blank','decision')
    for label in (*early,'pairing','criterion','diagonal','asymmetry'):
        reach = short(checks[label])
        require(not reach & late, 'late dependency in '+label+repr(reach & late))
        if label in early:
            require(not reach & chart, 'chart dependency in '+label+repr(reach & chart))
        if label in early[:7]:
            block = {'DirectionTests','ContactTransport','ContactForward','hs_perp_motion','Bridge'}
            require(not reach & block, 'geometric requirement in '+label+repr(reach & block))
    require(not short(checks['blank']) & {'contact_empty','contact_place','contact_cover','DirectionTests'},
            'prior geometric input in blank')
    require({'reading_blank','reading_hit'} <= short(checks['decision']), 'missing decision reduction')
    require({'raw_axis_total','raw_echo','raw_reproduce'} <= short(checks['return']), 'missing return law')
    require({'raw_contact','raw_involution','raw_asymmetry','raw_diagonal','contact_record'} <=
            short(checks['record']), 'missing recorded result')
    require({'contact_chart','raw_pair'} <= short(checks['diagonal']), 'missing chart comparison')
    require('an_quarter' in short(checks['asymmetry']), 'missing nontrivial motion')
    require('hs_response_exists' in short(checks['existence']), 'missing constructed instance')
    require(not any(n.startswith(ns+'Split.') for n in checks['existence']), 'second plane used')
    for key in ('record','bilinear','growth','failure'):
        require('hs_response_exists' not in short(checks[key]), 'positive example used by '+key)
    require({'untwist','isotropic','no_mark','split_symmetric','split_diagonal'} <=
            short(checks['failure']), 'incomplete obstruction')
    require('repeat_growth' in short(checks['growth']), 'missing growth')
    lines = ['module\tkind\tname\tfirst_use\tproposition_inputs\tlocal_dependencies']
    for n,(m,k) in sorted(named.items()):
        full = ns+n
        require(full in model, 'unreachable declaration '+n)
        require(data[full][0]==k, 'kind mismatch '+n)
        scope = next((key for key in checks if full in checks[key]),'model')
        args = [var+'='+head for var,p,head,_ in props.get(full,[]) if p]
        local = sorted(key for key in named if ns+key in data[full][2])
        lines.append('\t'.join([m,k,n,scope,','.join(args) or '-',','.join(local) or '-']))
    totals = dict(checkpoint=verify.BASE, modules=len(READING), reachable=len(model),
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
    parser.add_argument('--refresh', action='store_true', help='replay and replace the comparison ledger')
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
        require((OUT/name).read_bytes() == content, 'changed comparison ledger '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes()) == raw, 'kernel ledger mismatch')
    print('Verified all',len(named),'new declarations. Checked both models and the hypothesis inventory.')
    if args.inventory:
        print('Saved results checked. No Lean process started.')


if __name__ == '__main__':
    main()

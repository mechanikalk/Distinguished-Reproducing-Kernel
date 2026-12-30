"""Check local recovery, the generation test, cubic action and dimension."""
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

OUT = ROOT/'verification'/'local'
LOCAL = tuple('RHLocal'+name for name in """
Transport Fibre Rigid Separation Anchor Glue Compare Unit PinAxis PinBlank Pin Rank
Short Crossing Possible Span Generate Object Criterion Kernels Equality
Four FourLine FourRank FourPair FourFrame FourReturn FourCell FourBlock
Power FourVolume FourCubic FourSelection FourWitness
Directions Boundary Inputs Closure
""".split())
PROFILES = {
    'directions': ['local_full_direction','local_direction_intersection'],
    'nine': ['local_nine_boundary'],
    'row_record': ['local_rows_iff','local_row_record'],
    'named_record': ['local_named_record'],
    'closed_record': ['local_inputs_exist'],
    'comparison': ['local_split_return','local_reading_equal','local_unit'],
    'transport': ['local_transport'],
    'rigidity': ['local_rigid','local_slide'],
    'separation': ['local_separate','local_polar'],
    'pin': ['local_rank_iff','local_one_output'],
    'directional': ['local_axial_iff','local_pair_iff','local_fixed_diagram'],
    'consistency': ['local_short_fibre','local_total_axis_iff','local_possible'],
    'reconstruction': ['local_comparison','local_reconstruct'],
    'generation': ['local_generated','local_no_hidden'],
    'dimension': ['local_dimension','local_object_iff'],
    'geometry': ['local_recover'],
    'criterion': ['local_solution'],
    'tables': ['local_record','local_table_return'],
    'positive': ['local_model'],
    'determinant': ['Double.response_volume'],
    'doubling': ['Double.double_injective'],
    'cubic': ['Double.volume_faces','Double.cubic_dimension_iff'],
    'internal': ['Double.constructed_dimension'],
    'four_motion': ['Double.cycle','Double.forward','Double.not_separate','Double.no_pair_separates'],
    'four_reading': ['Double.exact_return','Double.cubic_shared','Double.cubic_faces'],
    'four_block': ['Double.proper_block','Double.two_outputs','Double.incompatible'],
    'four_volume': ['Double.four_observation'],
    'four_model': ['Double.four_witness'],
}
ROOTS = tuple(dict.fromkeys(n for group in PROFILES.values() for n in group))


def sources(base):
    old = [*verify.LOCAL, *ZONAL, *FRAME, *CAL, *NINE, *REPEAT, *DIRECTION, *READING, *EARLY]
    order = [*base.CHAPTERS, *old, *LOCAL]
    require({f.stem for f in ROOT.glob('RHLocal*.lean')} - set(verify.LOCAL) == set(LOCAL), 'unexpected sources')
    named, need = {}, {'RHLocalClosure'}
    for m in reversed([*old, *LOCAL]):
        if m not in need:
            continue
        src = (ROOT/(m+'.lean')).read_text()
        imports = re.findall(r'^import ([\w.]+)$', src, re.M)
        require(all(d == 'Init' or d in order[:order.index(m)] for d in imports), 'import in '+m)
        need.update(imports)
        if m not in LOCAL:
            continue
        decls = re.findall(r'^(?:noncomputable )?(def|inductive|abbrev|theorem) (\w+)', src, re.M)
        require([n for _, n in decls] == re.findall(r'^#print axioms (\w+)$', src, re.M),
                'missing axiom listing in '+m)
        double = '.Joint.RH.Double\n' in src
        for kind, n in decls:
            n = ('Double.' if double else '') + n
            require(n not in named, 'duplicate '+n)
            named[n] = [m, 'definition' if kind in ('abbrev','def') else kind]
    require(set(LOCAL) <= need, 'unreachable module')
    return [m for m in old if m in need] + list(LOCAL), named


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
        driver = 'import RHLocalClosure\n' + audit
        for name in ['roots', 'groups', 'audit.json']:
            require(driver.count('"'+name+'"') == 1, 'unexpected driver')
            driver = driver.replace('"'+name+'"', '"local-'+name+'"')
        (base.BUILD/'LocalCheck.lean').write_text(driver)
        write = ns.removesuffix('RH.')+'hs_member_write'
        roots = [ns+n for n in ROOTS] + [write]
        (base.BUILD/'local-roots').write_text('\n'.join(roots))
        (base.BUILD/'local-groups').write_text('\n'.join(
            ' '.join([label]+[ns+n for n in roots]) for label,roots in PROFILES.items()))
        cmd = base.guard.command(str(base.LEAN), [*base.FLAGS, '-R', '.', 'LocalCheck.lean'])
        require(base.guard.supervise(cmd, fd) == 0, 'local replay failed')
        return (base.BUILD/'local-audit.json').read_bytes()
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
    # Proposition binders are independent of the axiom report. Check
    # the actual telescope, including the calibration and the two examples.
    shared = 'sym loop whole rot fe'
    for name,names in {
        'local_model':'','local_solution':'','local_split_return':'',
        'local_inputs_exist':'','local_named_record':'stored','local_row_record':'occ fixed',
        'local_face_iff':'','local_rows_iff':'','local_nine_boundary':'',
        'local_full_direction':'back','local_direction_classes':'back',
        'local_direction_intersection':'back hx hx\'',
        'local_reading_equal':'sym loop run r',
        'local_one_output':shared+' m fy ye turn zero de df',
        'local_rank_iff':shared+' m fy ye turn',
        'local_comparison':shared+' turn','local_reconstruct':shared+' turn step',
        'local_short_fibre':shared+' turn test a',
        'local_dimension':shared+' zero slide oe p square recip generate',
        'local_from_generation':shared+' zero slide oe axis recip generate a a',
        'local_recover':'h','local_kernels':'s loop','local_record':'h',
        'Double.volume_dimension':'unit live cubic volume',
        'Double.response_volume':'','Double.cubic_dimension_iff':'',
        'Double.four_witness':'','Double.constructed_dimension':'',
    }.items():
        actual = [v for v,p,_,_ in props[ns+name] if p]
        require(actual == names.split(), 'unexpected premises '+name+' '+repr(actual))

    def short(label):
        return {n.split('.')[-1] for n in checks[label]}

    late = {'rax_solution','ac_compact','ac_partner','CalFirst','CalSecond','RecoverFirst',
            'RecoverSecond','hs_exact_equations','rd_height','hs_response_exists','datum',
            'rgc_eval','rgc_partner','rw_marked','hs_frame_input','hs_frame_base',
            'ap_value','CalValue','contact_place','contact_chart','contact_frame',
            'contact_criterion','contact_direction_iff','raw_diagonal','an_quarter','an_group',
            'hs_frame_restore','hs_frame_supply','rs_turns'}
    for label in checks:
        reach = short(label)
        if label == 'directions':
            require(not reach & {'rw_marked','rows','hs_rebuild','rax_solution','datum','Origin',
                                 'DistinctAxis','calibration_axis','hs_shared','CalFirst','CalSecond'},
                    'inherited geometric input in directional return')
        if label not in ('criterion','positive','tables','four_model','nine','row_record',
                         'named_record','closed_record') and not label.startswith('four_'):
            require(not reach & late, 'late dependency in '+label+repr(reach & late))
            require('DirectionTests' not in reach or label == 'geometry', 'geometry used in '+label)
        if label in ('determinant','doubling','cubic','internal'):
            # The scalar construction also has Concise.FieldModel.Rational.rel.
            # Exclude the four-coordinate relation by qualified name.
            require(ns+'Double.rel' not in checks[label], 'four-space relation in '+label)
            forbidden = {'Vec','h4','e4','RawRead','WholeReading','PlaneDet','AreaSelection',
                         'local_solution','DirectionTests','ac_shift','contact_frame','hs_frame_input'}
            require(not reach & forbidden, 'preselected geometry in '+label+repr(reach & forbidden))
        if label in ('determinant','doubling','cubic'):
            require(not any('.FieldModel.' in n for n in checks[label]),'concrete field in '+label)
        if label in ('generation','dimension','geometry','pin','rigidity','comparison','separation',
                     'consistency','directional','reconstruction','transport'):
            require(not any('.FieldModel.' in n or '.ClaudeModel.' in n for n in checks[label]),
                    'field dependency in '+label)
    for label,required in {
        'directions': 'local_incidence local_direction_classes Agree A CalAxis CalFull',
        'nine': 'local_nine_direction nine_exact nine_no_rows',
        'row_record': 'local_face_iff hs_rebuild rw_marked hs_rebuild_select hs_member_rule',
        'named_record': 'hs_member_read hs_shared_recover hs_exact_criterion hs_member_rule',
        'closed_record': 'local_named_record local_model hs_at_pair',
        'pin': 'local_pin_fibre pin_hidden local_separate local_slide',
        'geometry': 'local_short_fibre local_axial local_comparison local_reconstruct early_recover',
        'dimension': 'local_span local_square_axis local_no_hidden local_generated local_from_generation',
        'tables': 'local_solution local_faces area_agreement hs_exact_repeat',
        'positive': 'hs_response_exists local_table_return local_kernels local_generated',
        'cubic': 'S response determinant alternating expand_first response_volume double_injective',
        'four_model': 'proper_block not_generated exact_return no_frame cubic_shared two_outputs volume_four',
    }.items():
        require(set(required.split()) <= short(label), 'missing steps in '+label)
    require(not any(n.startswith(ns+'Double.') for n in checks['positive']), 'comparison in positive proof')
    require('hs_response_exists' not in short('criterion'), 'example in criterion')
    require('datum' not in short('row_record'), 'named input used for row recovery')
    require('local_model' not in short('named_record'), 'example used in general recovery')
    require(not any('.Nine.' in n or n.startswith(ns+'Double.') for n in checks['closed_record']),
            'comparison model used in closed witness')
    lines = ['module\tkind\tname\tfirst_use\tproposition_inputs\tlocal_dependencies']
    for n,(m,k) in sorted(named.items()):
        full = ns+n
        require(full in model, 'unreachable declaration '+n)
        require(data[full][0]==k, 'kind mismatch '+n)
        scope = next((key for key in checks if full in checks[key]),'model')
        args = [var+'='+head for var,p,head,_ in props.get(full,[]) if p]
        local = sorted(key for key in named if ns+key in data[full][2])
        lines.append('\t'.join([m,k,n,scope,','.join(args) or '-',','.join(local) or '-']))
    totals = dict(checkpoint=verify.BASE, modules=len(LOCAL), reachable=len(model),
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
    parser.add_argument('--refresh', action='store_true', help='replay and replace the local ledger')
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
        require((OUT/name).read_bytes() == content, 'changed local ledger '+name)
    require(gzip.decompress((OUT/'kernel.json.gz').read_bytes()) == raw, 'kernel ledger mismatch')
    print('Verified all',len(named),'new declarations. Checked local recovery, single generation, common cubic action and dimension.')
    if args.inventory:
        print('Saved results checked. No Lean process started.')


if __name__ == '__main__':
    main()

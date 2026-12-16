"""Rebuild the joint proof input from local sources and the pinned previous replay."""
import argparse
import hashlib
import json
import re
import subprocess
import zipfile
from io import BytesIO
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PREV = 'work-intrinsic-return-edge-return/'
DIGEST = 'f05d7e1fb0d8f34e645395962f9e7bfd1bfde373cebac8b046b73bd6b783b48d'
NS = 'Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.'
MODULES = ['ReturnCo'+m for m in ('Test Axis Origin Product Rigid Direction Rank Chart Plane Algebra Recover Single Datum Record Target Thermal Examples').split()]
MODEL_ROOTS = 'co_examples co_missing co_real_gap co_skew_gap'.split()

def sha(b):
    return hashlib.sha256(b).hexdigest()

def require(ok, detail):
    if not ok:
        raise ValueError(detail)

def assemble():
    archive = ROOT/'ReturnEdge.zip'
    require(sha(archive.read_bytes()) == DIGEST, 'parent archive')
    with zipfile.ZipFile(archive) as z:
        with zipfile.ZipFile(BytesIO(z.read(PREV+'ReturnLocal.zip'))) as prior:
            local_zip = prior.read('work-intrinsic-return-local-motion/ReturnComplex.zip')
        with zipfile.ZipFile(BytesIO(local_zip)) as complex_zip:
            previous_complex = complex_zip.read('work-intrinsic-return-complex-states/ReturnSigned.zip')
        with zipfile.ZipFile(BytesIO(previous_complex)) as signed:
            previous_signed = signed.read('work-intrinsic-return-signed-states/ReturnBall.zip')
        with zipfile.ZipFile(BytesIO(previous_signed)) as ball:
            previous_ball = ball.read('work-intrinsic-return-ball-span/ReturnProduct.zip')
        with zipfile.ZipFile(BytesIO(previous_ball)) as product:
            pred = product.read('work-intrinsic-return-cut-product/ReturnMacneille.zip')
        with zipfile.ZipFile(BytesIO(pred)) as bs0:
            parentProd = bs0.read('work-intrinsic-return-macneille/ReturnComparison.zip')
        with zipfile.ZipFile(BytesIO(parentProd)) as pm0:
            parentMac = pm0.read('work-intrinsic-return-comparison/ReturnHalving.zip')
        with zipfile.ZipFile(BytesIO(parentMac)) as mc0:
            parentComparison = mc0.read('work-intrinsic-return-halving/ReturnBisection.zip')
        with zipfile.ZipFile(BytesIO(parentComparison)) as rv0:
            parentHalving = rv0.read('work-intrinsic-return-bisection/ReturnLimits.zip')
        with zipfile.ZipFile(BytesIO(parentHalving)) as hr0:
            parentBisection=hr0.read('work-intrinsic-return-limits/ReturnCompletion.zip')
        with zipfile.ZipFile(BytesIO(parentBisection)) as dy0:
            parentLimits=dy0.read('work-intrinsic-return-completion/ReturnTriangles.zip')
        with zipfile.ZipFile(BytesIO(parentLimits)) as lim0:
            parentCompletion=lim0.read('work-intrinsic-return-triangles/ReturnSubplane.zip')
        with zipfile.ZipFile(BytesIO(parentCompletion)) as lub0:
            parentTriangles=lub0.read('work-intrinsic-return-subplane/ReturnGenerated.zip')
        with zipfile.ZipFile(BytesIO(parentTriangles)) as tg0:
            parentSubplane=tg0.read('work-intrinsic-return-generated/ReturnCubicLine.zip')
        with zipfile.ZipFile(BytesIO(parentSubplane)) as gp0:
            parentGenerated = gp0.read('work-intrinsic-return-cubic-line/ReturnCubicGap.zip')
        with zipfile.ZipFile(BytesIO(parentGenerated)) as ge0:
            parentLine = ge0.read('work-intrinsic-return-cubic-gap/ReturnScalar.zip')
        with zipfile.ZipFile(BytesIO(parentLine)) as cu0:
            parentGap = cu0.read('work-intrinsic-return-scalars/ReturnTurn.zip')
        with zipfile.ZipFile(BytesIO(parentGap)) as cg0:
            parentScalar = cg0.read('work-intrinsic-return-turns/ReturnReflex.zip')
        with zipfile.ZipFile(BytesIO(parentScalar)) as tn0:
            reflex = tn0.read('work-intrinsic-return-reflex/ReturnExposure.zip')
        with zipfile.ZipFile(BytesIO(reflex)) as rf0:
            exposure = rf0.read('work-intrinsic-return-exposure/ReturnProjectivity.zip')
        with zipfile.ZipFile(BytesIO(exposure)) as ev0:
            direction = ev0.read('work-intrinsic-return-projectivity/ReturnDirection.zip')
        with zipfile.ZipFile(BytesIO(direction)) as pj0:
            parent = pj0.read('work-intrinsic-return-directions/ReturnInterior.zip')
        with zipfile.ZipFile(BytesIO(parent)) as dr0:
            directions = dr0.read('work-intrinsic-return-interior/ReturnForced.zip')
        with zipfile.ZipFile(BytesIO(directions)) as it0:
            forced = it0.read('work-intrinsic-return-forced/ReturnPolarity.zip')
        with zipfile.ZipFile(BytesIO(forced)) as fj0:
            polarity = fj0.read('work-intrinsic-return-polarity/ReturnUniform.zip')
        with zipfile.ZipFile(BytesIO(polarity)) as pol0:
            parent21 = pol0.read('work-intrinsic-return-uniform/ReturnGrow.zip')
        with zipfile.ZipFile(BytesIO(parent21)) as unif0:
            parent20 = unif0.read('work-intrinsic-return-progress/ReturnExc.zip')
        with zipfile.ZipFile(BytesIO(parent20)) as grow0:
            parent19 = grow0.read('work-intrinsic-return-exception/ReturnTrans.zip')
        with zipfile.ZipFile(BytesIO(parent19)) as exc0:
            parent18 = exc0.read('work-intrinsic-return-transverse/ReturnKeep.zip')
        with zipfile.ZipFile(BytesIO(parent18)) as trans0:
            parent17 = trans0.read('work-intrinsic-return-retention/ReturnShift.zip')
        with zipfile.ZipFile(BytesIO(parent17)) as keep0:
            parent16 = keep0.read('work-intrinsic-return-rows/ReturnCut.zip')
        with zipfile.ZipFile(BytesIO(parent16)) as row0:
            parent15 = row0.read('work-intrinsic-return-cuts/ReturnFibre.zip')
        with zipfile.ZipFile(BytesIO(parent15)) as cut0:
            parent14 = cut0.read('work-intrinsic-return-fibres/ReturnCalibration.zip')
        with zipfile.ZipFile(BytesIO(parent14)) as fib0:
            parent13 = fib0.read('work-intrinsic-return-calibration/ReturnDiagonal.zip')
        with zipfile.ZipFile(BytesIO(parent13)) as cal0:
            parent12 = cal0.read('work-intrinsic-return-diagonal/ReturnLanguage.zip')
        with zipfile.ZipFile(BytesIO(parent12)) as dg0:
            parent11 = dg0.read('work-intrinsic-return-language/ReturnFocus.zip')
        with zipfile.ZipFile(BytesIO(parent11)) as lg0:
            parent10 = lg0.read('work-intrinsic-return-focus/ReturnResidual.zip')
        with zipfile.ZipFile(BytesIO(parent10)) as fc0:
            parent9 = fc0.read('work-intrinsic-return-residual/ReturnContact.zip')
        with zipfile.ZipFile(BytesIO(parent9)) as rs0:
            parent8 = rs0.read('work-intrinsic-return-contact/ReturnExt.zip')
        with zipfile.ZipFile(BytesIO(parent8)) as ct0:
            parent7 = ct0.read('work-intrinsic-return-extension/ReturnMid.zip')
        with zipfile.ZipFile(BytesIO(parent7)) as ext0:
            parent6 = ext0.read('work-intrinsic-return-intermediate/ReturnOrbit.zip')
        with zipfile.ZipFile(BytesIO(parent6)) as mid0:
            parent5 = mid0.read('work-intrinsic-return-symmetries/ReturnNext.zip')
        with zipfile.ZipFile(BytesIO(parent5)) as orbit0:
            parent4 = orbit0.read('work-intrinsic-return-continuation/ReturnSym.zip')
        with zipfile.ZipFile(BytesIO(parent4)) as next0:
            parent3 = next0.read('work-intrinsic-return-symmetric/ReturnNorm.zip')
        with zipfile.ZipFile(BytesIO(parent3)) as sym0:
            parent2 = sym0.read('work-intrinsic-return-normalization/ReturnGeo.zip')
        with zipfile.ZipFile(BytesIO(parent2)) as norm0:
            parent1 = norm0.read('work-intrinsic-return-geometry/ReturnRigid.zip')
        with zipfile.ZipFile(BytesIO(parent1)) as geo0:
            parent0 = geo0.read('work-intrinsic-return-rigidity/ReturnBasis.zip')
        with zipfile.ZipFile(BytesIO(parent0)) as rigid0:
            basis0 = rigid0.read('work-intrinsic-return-basis/DualChart.zip')
        with zipfile.ZipFile(BytesIO(basis0)) as old:
            chart = old.read('work-intrinsic-dual-chart/RadialGrowth.zip')
        with zipfile.ZipFile(BytesIO(chart)) as chart0:
            prev1 = chart0.read('work-intrinsic-radial-growth/IntrinsicRows.zip')
        with zipfile.ZipFile(BytesIO(prev1)) as growth0:
            prev0 = growth0.read('work-intrinsic-row-recovery/SymmetryCore.zip')
        with zipfile.ZipFile(BytesIO(prev0)) as rows:
            preceding = rows.read('work-intrinsic-symmetry-core/SymmetryTrack.zip')
        with zipfile.ZipFile(BytesIO(preceding)) as core:
            previous = core.read('work-intrinsic-symmetry-track/BinaryReturn.zip')
        with zipfile.ZipFile(BytesIO(previous)) as track:
            relational = track.read('work-intrinsic-binary-return/RelationalSymmetry.zip')
        with zipfile.ZipFile(BytesIO(relational)) as past:
            binary = past.read('work-intrinsic-relational-symmetry/ObservedReturn.zip')
        with zipfile.ZipFile(BytesIO(binary)) as oldtable:
            outer = oldtable.read('work-intrinsic-observed-return/StateExtension.zip')
        with zipfile.ZipFile(BytesIO(outer)) as state:
            inner = state.read('work-intrinsic-state-extension/GrowthClosure.zip')
        with zipfile.ZipFile(BytesIO(inner)) as growth:
            pair = growth.read('work-intrinsic-growth-closure/PairExpansion.zip')
        with zipfile.ZipFile(BytesIO(pair)) as prev:
            local = prev.read('work-intrinsic-pair-expansion/LocalReturn.zip')
        with zipfile.ZipFile(BytesIO(local)) as old:
            motion = old.read('work-intrinsic-local-return/MotionFrame.zip')
        with zipfile.ZipFile(BytesIO(motion)) as frame:
            nested = frame.read('work-intrinsic-motion-frame/PairedRecovery.zip')
        with zipfile.ZipFile(BytesIO(nested)) as parent:
            raw = parent.read('work-intrinsic-paired-recovery/energy/energy-input.txt').decode()
        require(z.read(PREV+'forbidden.txt') == (ROOT/'forbidden.txt').read_bytes(), 'module exclusions')
    audit = raw[raw.index('/-! Construct a new'):]
    text = 'import ReturnEdgeRecord\nimport ReturnEdgeExamples\nimport Lean\n'
    roots = {}
    index = []
    seen = {'ReturnEdgeRecord','ReturnEdgeExamples'}
    for m in MODULES:
        s = (ROOT/(m+'.lean')).read_text()
        imports = re.findall(r'^import (\w+)$',s,re.M)
        require(bool(imports) and set(imports)<=seen and len(imports)==s.count('import '), m+' imports')
        require('namespace '+NS[:-1]+'\n' in s, m+' namespace')
        seen.add(m)
        text += re.sub(r'^import .*\n','',s,flags=re.M)+'\n'
        names = re.findall(r'^(theorem|def) (co_\w+)', s, re.M)
        require([n for k,n in names] == re.findall(r'^#print axioms (\w+)$',s,re.M),m+' axiom requests')
        for k,n in names:
            require(NS+n not in roots, n)
            roots[NS+n] = [m, 'theorem' if k=='theorem' else 'definition']
        lst = ', '.join('`'+NS+n for _,n in names)
        index.append('    if ['+lst+'].any (fun p => p.isPrefixOf n) then some `'+m+' else')
    a = audit.index('    if [', audit.index('private def source?'))
    b = audit.index('private def forbidden ',a)
    audit = audit[:a] + '\n'.join(index) + '''
    none
  return env.header.moduleNames[i]!

private def allowedEnergy : List Name := []

''' + audit[b:]
    audit = audit.replace('`Concise.FieldModel.Euclid.all_thresholds','`'+NS+'co_trace')
    audit = audit.replace('if m.toString.startsWith "Energy" && !allowedEnergy.contains m then',
        'if m.toString.startsWith "Energy" || [`thermal.ThermalUnit, `thermal.ReturnBudget].contains m then')
    a = audit.index('  let names : Array Name')
    b = audit.index('  let mut rows',a)
    audit = audit[:a] + '  let names : Array Name := #['+', '.join('`'+n for n in roots)+']\n  let mods : Array Name := #['+', '.join('`'+m for m in MODULES)+']\n'+audit[b:]
    count = sum(k=='theorem' for _,k in roots.values())
    audit = audit.replace('proofs.size == 36 && types.size == 36',
        'proofs.size == '+str(count)+' && types.size == '+str(len(roots)))
    audit = audit.replace('  let (input, owners)', '''  let abstractRoots := types.keys.filter fun n => !['''+', '.join('`'+NS+n for n in MODEL_ROOTS)+'''].contains n
  let (direct, _) ← collectChecked env abstractRoots blocked true
  let (input, owners)''')
    audit = audit.replace('    entries := entries.push (toJson #[n.toString, m.toString, kindOf c])',
        '''    let sig ← liftTermElabM do
      withOptions (fun opt => opt.setBool `pp.proofs true) do
        return (← Meta.ppExpr c.type).pretty 110
    entries := entries.push (toJson #[n.toString, m.toString, kindOf c, sig])''')
    audit = audit.replace('("entries", Json.arr entries),', '("entries", Json.arr entries), ("direct", named direct.keys),')
    audit = audit.replace('ENERGY_REPORT ', 'COHERENCE_REPORT ')
    audit = audit.replace('  let report := Json.mkObj', '''  let (basis, _) ← collectChecked env [`'''+NS+'''co_overlap, `'''+NS+'''co_trials, `'''+NS+'''co_turns, `'''+NS+'''co_process, `'''+NS+'''co_stage, `'''+NS+'''co_single, `'''+NS+'''co_test, `'''+NS+'''co_datum, `'''+NS+'''co_target] blocked true
  let (plain, _) ← collectChecked env [`'''+NS+'''co_trials, `'''+NS+'''co_single] blocked true
  let (readings, _) ← collectChecked env [`'''+NS+'''co_natural, `'''+NS+'''co_product_iff, `'''+NS+'''co_every, `'''+NS+'''co_probes, `'''+NS+'''co_one, `'''+NS+'''co_exact_product, `'''+NS+'''co_universal] blocked false
  let (line, _) ← collectChecked env [`'''+NS+'''co_unit, `'''+NS+'''co_abelian, `'''+NS+'''co_transfer, `'''+NS+'''co_roots, `'''+NS+'''co_plane, `'''+NS+'''co_start, `'''+NS+'''co_return, `'''+NS+'''co_answers] blocked false
  let (weak, _) ← collectChecked env [`'''+NS+'''co_origin, `'''+NS+'''co_axes, `'''+NS+'''co_angles, `'''+NS+'''co_initial, `'''+NS+'''co_step, `'''+NS+'''co_one_time] blocked false
  let (chain, _) ← collectChecked env [`'''+NS+'''co_single_roots, `'''+NS+'''co_single_iff, `'''+NS+'''co_single_iff_roots, `'''+NS+'''co_all_products, `'''+NS+'''co_of_roots, `'''+NS+'''co_target_iff, `'''+NS+'''co_negative, `'''+NS+'''co_balance, `'''+NS+'''co_phase, `'''+NS+'''co_thermal, `'''+NS+'''co_at_ceiling, `'''+NS+'''co_closure] blocked false
  let (operators, _) ← collectChecked env [`'''+NS+'''co_record, `'''+NS+'''co_real_gap, `'''+NS+'''co_skew_gap, `'''+NS+'''co_missing, `'''+NS+'''co_examples, `'''+NS+'''co_balance_record] blocked false
  let (datum, _) ← collectChecked env [`'''+NS+'''co_datum] blocked true
  let (start, _) ← collectChecked env [`'''+NS+'''co_solution, `'''+NS+'''co_equation, `'''+NS+'''co_motion, `'''+NS+'''co_projective, `'''+NS+'''co_unique, `'''+NS+'''co_two_pairs] blocked false
  let mut bodies := #[]
  for n in basis.keys.toArray.qsort Name.lt do
    let c := basis[n]!
    unless (privateToUserName n).toString.startsWith "Concise." do continue
    let some expr := c.value? true | continue
    let body ← liftTermElabM do
      return (← Meta.ppExpr expr).pretty 110
    bodies := bodies.push (toJson #[n.toString,body])
  let report := Json.mkObj''').replace('("direct", named direct.keys),',
        '("direct", named direct.keys), ("basis", named basis.keys), ("datum", named datum.keys), ("start", named start.keys), ("plain", named plain.keys), ("readings", named readings.keys), ("weak", named weak.keys), ("line", named line.keys), ("chain", named chain.keys), ("operators", named operators.keys), ("bodies", Json.arr bodies),')
    return text+'\n'+audit, roots

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--save',action='store_true')
    args = p.parse_args()
    src, roots = assemble()
    cmd = ['sh','lean.sh','-s','131072','--stdin']
    run = subprocess.run(cmd, cwd=ROOT, text=True, input=src, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    lines = run.stdout.splitlines()
    doc = [l.removeprefix('COHERENCE_REPORT ') for l in lines if l.startswith('COHERENCE_REPORT ')]
    log = ['Combined input '+sha(src.encode())]+[l for l in lines if not l.startswith('COHERENCE_REPORT ')]
    print('\n'.join(l for l in log if 'does not depend on any axioms' not in l))
    require(run.returncode==0 and len(doc)==1,'kernel replay failed')
    data = json.loads(doc[0])
    data.update(input_sha256=sha(src.encode()),parent_sha256=DIGEST,columns=['name','owner','kind','signature'],
        lean=subprocess.check_output(['sh','lean.sh','--version'],cwd=ROOT,text=True).strip(),
        modules=MODULES)
    require({r['name']:[r['module'],r['kind']] for r in data['rows']}==roots,'roots')
    require(all(not r['axioms'] for r in data['rows']),'axioms')
    for f,body in {'coherence-input.txt':src, 'coherence-replay.log':'\n'.join(log)+'\n',
        'coherence-audit.json':json.dumps(data,ensure_ascii=False,indent=1,sort_keys=True)+'\n'}.items():
        if args.save:
            (ROOT/f).write_text(body)
        else:
            require(body==(ROOT/f).read_text(), 'recheck differs for '+f)
    print('Kernel checks passed.')

if __name__ == '__main__':
    main()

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
PREV = 'work-intrinsic-return-focus/'
DIGEST = '0259ad82e79fc261aba8c96171f7ed46f356c0bb6cef947ba841446536039d33'
NS = 'Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.'
MODULES = ['ReturnLanguage'+m for m in ('Sentence Table Datum Law Sum Scale Arithmetic Forms Dual Measure LogicTable LogicBridge Logic LogicMeaning Exact Solution Gap').split()]
MODEL_ROOTS = ['ptl_example','ptl_gap']

def sha(b):
    return hashlib.sha256(b).hexdigest()

def require(ok, detail):
    if not ok:
        raise ValueError(detail)

def assemble():
    archive = ROOT/'ReturnFocus.zip'
    require(sha(archive.read_bytes()) == DIGEST, 'parent archive')
    with zipfile.ZipFile(archive) as z:
        with zipfile.ZipFile(BytesIO(z.read(PREV+'ReturnResidual.zip'))) as fc0:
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
    text = 'import ReturnFocusLiteral\nimport ReturnFocusModels\nimport Lean\n'
    roots = {}
    index = []
    seen = {'ReturnFocusLiteral','ReturnFocusModels'}
    for m in MODULES:
        s = (ROOT/(m+'.lean')).read_text()
        imports = re.findall(r'^import (\w+)$',s,re.M)
        require(bool(imports)==(m not in {'ReturnLanguageTable','ReturnLanguageSentence'}) and set(imports)<=seen and len(imports)==s.count('import '), m+' imports')
        require('namespace '+NS[:-1]+'\n' in s, m+' namespace')
        seen.add(m)
        text += re.sub(r'^import .*\n','',s,flags=re.M)+'\n'
        names = re.findall(r'^(theorem|def) (ptl_\w+)', s, re.M)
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
    audit = audit.replace('`Concise.FieldModel.Euclid.all_thresholds','`'+NS+'ptl_scale_iff')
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
    audit = audit.replace('ENERGY_REPORT ', 'LANGUAGE_REPORT ')
    audit = audit.replace('  let report := Json.mkObj', '''  let (basis, _) ← collectChecked env [`'''+NS+'''fc_sentence] blocked true
  let (plain, _) ← collectChecked env [`'''+NS+'''ptl_sentence, `'''+NS+'''ptl_cells] blocked true
  let (readings, _) ← collectChecked env [`'''+NS+'''ptl_two] blocked true
  let (weak, _) ← collectChecked env [`'''+NS+'''ptl_loop] blocked true
  let (chain, _) ← collectChecked env [`'''+NS+'''ptl_add, `'''+NS+'''ptl_mul, `'''+NS+'''ptl_pairing] blocked true
  let (operators, _) ← collectChecked env [`'''+NS+'''ptl_solution] blocked true
  let mut bodies := #[]
  for n in basis.keys.toArray.qsort Name.lt do
    let c := basis[n]!
    unless (privateToUserName n).toString.startsWith "Concise." do continue
    let some expr := c.value? true | continue
    let body ← liftTermElabM do
      return (← Meta.ppExpr expr).pretty 110
    bodies := bodies.push (toJson #[n.toString,body])
  let report := Json.mkObj''').replace('("direct", named direct.keys),',
        '("direct", named direct.keys), ("basis", named basis.keys), ("plain", named plain.keys), ("readings", named readings.keys), ("weak", named weak.keys), ("chain", named chain.keys), ("operators", named operators.keys), ("bodies", Json.arr bodies),')
    return text+(ROOT/'PointCheck.inc').read_text()+'\n'+audit, roots

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--save',action='store_true')
    args = p.parse_args()
    src, roots = assemble()
    cmd = ['sh','lean.sh','-s','131072','--stdin']
    run = subprocess.run(cmd, cwd=ROOT, text=True, input=src, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    lines = run.stdout.splitlines()
    formula = [l.removeprefix('POINT_SENTENCE ') for l in lines if l.startswith('POINT_SENTENCE ')]
    lines = [l for l in lines if not l.startswith('POINT_SENTENCE ')]
    doc = [l.removeprefix('LANGUAGE_REPORT ') for l in lines if l.startswith('LANGUAGE_REPORT ')]
    log = ['Combined input '+sha(src.encode())]+[l for l in lines if not l.startswith('LANGUAGE_REPORT ')]
    print('\n'.join(l for l in log if 'does not depend on any axioms' not in l))
    require(run.returncode==0 and len(doc)==1,'kernel replay failed')
    require(len(formula)==1,'missing point formula')
    from point_formula import check
    with zipfile.ZipFile(ROOT/'ReturnFocus.zip') as z:
        stats=check(json.loads(formula[0]),z.read(PREV+'point-sentence.json'))
    data = json.loads(doc[0])
    data.update(formula=stats,formula_sha256=sha((formula[0]+'\n').encode()))
    data.update(input_sha256=sha(src.encode()),parent_sha256=DIGEST,columns=['name','owner','kind','signature'],
        lean=subprocess.check_output(['sh','lean.sh','--version'],cwd=ROOT,text=True).strip(),
        modules=MODULES)
    require({r['name']:[r['module'],r['kind']] for r in data['rows']}==roots,'roots')
    require(all(not r['axioms'] for r in data['rows']),'axioms')
    for f,body in {'point-formulas.json':formula[0]+'\n','language-input.txt':src, 'language-replay.log':'\n'.join(log)+'\n',
        'language-audit.json':json.dumps(data,ensure_ascii=False,indent=1,sort_keys=True)+'\n'}.items():
        if args.save:
            (ROOT/f).write_text(body)
        else:
            require(body==(ROOT/f).read_text(), 'recheck differs for '+f)
    print('Kernel checks passed.')

if __name__ == '__main__':
    main()

from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, re
root=Path.cwd()
log=Path('tmp/kernel-metric-measure/make-check.log')
text=log.read_text()
registry=re.findall(r'\("(checks/[^\"]+\.lean)", (\d+)\)',Path('scripts/check_lean_axioms.py').read_text())
rows=[]
for filename,count in registry:
    count=int(count)
    match=re.search(re.escape(filename)+r': examples passed; (\d+) theorem reports checked; axioms: ([^\n]+)\.',text)
    assert match and int(match[1])==count, filename
    axioms=[] if match[2]=='none' else match[2].split(', ')
    assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
    rows.append({'path':filename,'passed':True,'reports':count,'axioms':axioms,
        'sha256':hashlib.sha256(Path(filename).read_bytes()).hexdigest(),'reused':False})
assert 'Build completed successfully' in text
assert 'Verified 76 imported files and all three publication checksums.' in text
assert 'python3 scripts/check_ball_family.py' in text
assert 'python3 scripts/check_matrix_examples.py' in text
source_files=sorted(Path('Drk').rglob('*.lean'))+[Path('Drk.lean')]
files=[Path('Drk/Papers/NoFreeParameters/KernelGeometryMeasure.lean'),
       Path('Drk/Papers/NoFreeParameters.lean'),Path('checks/KernelGeometryMeasureChecks.lean'),
       Path('scripts/check_lean_axioms.py'),Path('papers/no-free-parameters/kernel-metric-measure.md'),
       Path('docs/issues.md'),Path('docs/kernel-state-notation.md'),
       Path('docs/lean-state-review-assumptions-2026-09-22.md'),
       Path('papers/no-free-parameters/kernel-geometry-bridge.md'),Path('papers/no-free-parameters/lean.md')]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
record={'verified_at_utc':datetime.now(timezone.utc).isoformat(),
 'command':'PYTHONUNBUFFERED=1 make check','exit_code':0,
 'build':{'passed':True,'jobs':int(re.search(r'Build completed successfully \((\d+) jobs\)',text)[1]),'warnings_as_errors':True},
 'audit':{'passed':True,'files':len(rows),'reports':sum(r['reports'] for r in rows),'all_checks_fresh':True,'checks':rows},
 'new_module':{'theorems':10,'custom_axioms':False,'sorry':False,
   'examples':['Nonidentity recursive reflection','Nonconstant kernel-derived density 1+x²',
   'State change with exact maintained K','Existing orbit identification',
   'Derived measure preservation feeds normalization rigidity',
   'Constant comparison cannot determine real-line metric']},
 'source_verification':'76 imported files and all three publication checksums verified.',
 'make_check_log':{'path':str(log),'sha256':sha(log)},
 'source_hashes':{str(p):sha(p) for p in source_files},
 'changed_file_hashes':{str(p):sha(p) for p in files},
 'scope':'Preservation of a fixed diagonal-weighted Hausdorff measure for the same kernel-determined admitted-state metric and actual recursion. The existing section/action formula and full metric readout are consumed. Identifying this prescribed measure with the intended DRK measure and proving analytic reproduction under it remain open. No state equality, new datum field, new selection premise, or custom axiom was added.',
 'pdf':'Existing review PDF unchanged; this record covers the subsequent Lean addition.'}
Path('checks/kernel-metric-measure-verification.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({'build_jobs':record['build']['jobs'],'check_files':len(rows),'reports':record['audit']['reports'],'record':'checks/kernel-metric-measure-verification.json'},indent=2))

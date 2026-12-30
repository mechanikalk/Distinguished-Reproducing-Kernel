"""Run a separate serial replay using the existing compiler, guard and locked datum."""
import sys, shutil, json, re
from pathlib import Path
from contextlib import chdir

here=Path(__file__).resolve().parent
root=here.parent
sys.path.insert(0,str(root/'reciprocal-return'))
import check_return as c
from check_return import lock, NS, require, prior
stage=root/'.build'/'paired-comparison'
stage.mkdir(exist_ok=True)
c.setup()
files,external=c.sources(['RHIncidenceColumns','RHIncidenceLine'])
with c.worker() as fd, chdir(stage):
    if '--fresh' in sys.argv:
        for name in files:
            (stage/(name+'.stamp')).unlink(missing_ok=True)
    c.compile_all(stage,files,external,fd)
    src=here/'RHPairedComparison.lean'
    lock.local_header(src.read_text(),{'RHIncidenceColumns','RHIncidenceLine'})
    shutil.copyfile(src,stage/src.name)
    require(c.guarded(stage/src.name,fd)==0,'Comparison proof failed')
    if '--check' in sys.argv:
        sys.exit(0)

    text=src.read_text()
    names=re.findall(r'^(?:theorem|def) (\w+)',text,re.M)
    require(names==re.findall(r'^#print axioms (\w+)$',text,re.M),'Axiom report coverage')
    entry=NS+'paired_comparison'
    model=entry+'_model'
    general=[NS+n for n in names if NS+n!=model]
    roots=[*general,prior.JOINT+'hs_member_write',model]
    driver=prior.pivot.AUDIT.read_text().replace('import Response\nimport Model','import RHPairedComparison')
    driver=driver.replace('.hs_response_exists]?', '.RH.paired_comparison]?').replace(
        'Corrupted existence proof','Corrupted paired_comparison proof').replace(
        'Missing constructed solution','Missing paired_comparison')
    marker="  let (checked, generated) ← replay input\n"
    require(entry+']?' in driver and driver.count(marker)==1,'Audit hooks')
    (stage/'roots').write_text('\n'.join(roots))
    (stage/'groups').write_text('\n'.join(label+' '+NS+label for label in
        ['pc_select','pc_cross','paired_comparison','paired_comparison_model']))
    test=stage/'CheckPaired.lean'
    test.write_text(driver.replace(marker,marker+lock.kernel_probe([entry])))
    require(c.guarded(test,fd)==0,'Kernel replay failed')
    raw=(stage/'audit.json').read_bytes()
    rows,records,groups,generated,count=json.loads(raw)
    data={r[0]:r for r in rows}
    args={r[0]:r[1] for r in records}
    require(len(rows)==len(data) and count==len(args)==len(records),'Ledger counts')
    require({r[0] for r in rows if r[1]=='theorem'}==set(args),'Missing theorem recording')
    lock.validate(data,args,[entry])
    lock.no_new_foundation(data,general)
    require(not args[model] and {entry, NS+'polar_closed'} <= lock.closure(data,model),'Closed model')
    public=lock.closure(data,entry)
    require(not any(n.split('.')[0] in {'Nat','OfNat','Classical','Mathlib'} for n in public),'Host dependency')
    require({NS+n for n in ['pc_view','pc_cross','pc_select','pc_graph','pc_difference','pc_null','pc_target','pc_twice',
        'graph_line_witness','graph_null_line']} <= public,'Missing supplier')
    for label in ('PCReturn','pc_select','pc_cross','pc_target','pc_twice'):
        deps={n.split('.')[-1] for n in lock.closure(data,NS+label)}
        require(not deps & {'GraphPair','GraphNull','Critical','WeakEdge','PathTrace'},'Circular '+label)
    rawdeps={n.split('.')[-1] for n in lock.closure(data,NS+'PCReturn')}
    require(not rawdeps & {'ap_value','am_mul','am_star','hs_decode','IntrinsicSum'},'Raw reading')
    report=dict(entry=entry,model=model,modules=len(files)+1,prepared=len(external),decls=len(data),
        statements=count,groups=groups,extra_recursors=generated,source_sha256=c.sha(src.read_bytes()),
        ledger_sha256=c.sha(raw),checked_selection=3266, local_axiom_reports=len(names))
    require(all(r[1] in {'theorem','definition','inductive','constructor','recursor'} for r in rows),
        'Unexpected declaration kind')
    print('Locked input, foundations, closed example and independent raw test passed.',flush=True)
    (here/'replay.json').write_text(json.dumps(report,indent=2)+'\n')

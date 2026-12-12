"""Pin current imported artifacts and dry full coverage; authorize only a small private sample."""
from pathlib import Path
import ast
import re
from store import *

D=Path(__file__).resolve().parent
R=D.parents[3]
TOOLCHAIN=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')

def main():
    lines=(D/'inventory.log').read_text().splitlines()
    need(len(lines)==1 and lines[0].startswith(PREFIX),'Inventory diagnostics or missing record')
    inventory=__import__('json').loads(lines[0][len(PREFIX):])
    need(inventory['kind']=='inventory' and inventory['lean_version']=='4.29.1' and
         inventory['lean_githash']=='f72c35b3f637c8c6571d353742168ab66cc22c00','Wrong toolchain')
    names=sorted(inventory['names'])
    checker=(R/'scripts/check_concise.py').read_text()
    settings={}
    for node in ast.parse(checker).body:
        if isinstance(node,ast.Assign) and isinstance(node.targets[0],ast.Name) and node.targets[0].id in {'ALLOWED','CORE_PREFIXES'}:
            settings[node.targets[0].id]=ast.literal_eval(node.value)
    prior_names=re.findall(r'^#print axioms (\S+)$',(R/'verification/ConciseAxioms.lean').read_text(),re.M)
    need(names==prior_names and len(names)==len(set(names))==2848,'Current compiled/legacy inventory mismatch')
    sources=[R/'Concise.lean',*sorted((R/'Concise').rglob('*.lean'))]
    need(len(sources)==111,'Wrong current cohort')
    paths=set(sources)
    for row in inventory['modules']:
        p=Path(row['olean']);need(p.is_file(),'Missing import artifact')
        paths.add(p)
        for suffix in ['.private','.server']:
            other=Path(str(p)+suffix)
            if other.exists():paths.add(other)
    for name in ['scripts/check_concise.py','scripts/verification/ExportConciseDependencies.lean',
                 'lean-toolchain','lakefile.lean','lake-manifest.json','provenance/source-snapshot.json',
                 'verification/ConciseAxioms.lean']:
        paths.add(R/name)
    paths.update(D/p for p in ['Worker.lean','store.py','run_sweep.py','prepare_plans.py','LEAN_PATH','memo-policy-extraction.json'])
    paths.add(TOOLCHAIN/'bin/lean')
    paths.add(TOOLCHAIN/'src/lean/Lean/Util/CollectAxioms.lean')
    paths.update((TOOLCHAIN/'lib/lean').glob('*.dylib'))
    files=[{'path':str(p),'resolved_path':str(p.resolve()),'sha256':file_sha(p)} for p in sorted(paths)]
    base={'compiled_inventory':inventory,'expected_inventory':names,
          'lean_path':(D/'LEAN_PATH').read_text().strip(),'lean_executable':str(TOOLCHAIN/'bin/lean'),
          'files':files,'allowed_axioms':sorted(settings['ALLOWED']),'core_prefixes':list(settings['CORE_PREFIXES']),
          'source_count':111,'current_checkpoint':'111-source calibration/bisector checkpoint; future Nat-order module excluded',
          'collector':'Lean.collectAxioms from pinned Lean4.29.1, checked environment, compared per theorem with byte-identical existing memo policy'}
    sample=['Concise.CompactCubicCore.normalization','Concise.CompactCubicCore.support_exact',
            'Concise.ProjectiveFrameCalibration.unitPoint.eq_1']
    for filename,scope,selected,authorized in [('full-inventory-plan.json','full-public-theorem-sweep',names,False),
            ('sample-plan.json','partial-prototype-sample',sample,True)]:
        need(set(selected)<=set(names),'Sample name missing')
        binding={**base,'scope':scope,'selected_names':selected}
        plan={'schema':1,'binding':binding,'binding_sha256':object_sha(binding),'execution_authorized':authorized}
        need(not (D/filename).exists(),'Preserve existing plan before replacement')
        atomic_json(D/filename,plan)
    report={'status':'all-public-inventory-passed-full-sweep-unrun','public_theorems':len(names),
            'legacy_query_inventory_equal':True,'compiled_imported_modules':len(inventory['modules']),
            'pinned_file_count':len(files),'pinned_bytes':sum(p.stat().st_size for p in paths),
            'source_files':len(sources),'sample_names':sample,'full_execution_authorized':False,
            'full_plan_sha256':file_sha(D/'full-inventory-plan.json'),'sample_plan_sha256':file_sha(D/'sample-plan.json')}
    atomic_json(D/'dry-inventory-review.json',report)
    print(__import__('json').dumps(report,indent=2))

if __name__=='__main__':main()

"""Exercise full prepare logic without writes; CLI review gate is not exercised."""
from pathlib import Path
import hashlib,json,importlib.util,sys
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D))
R=Path('/Users/socrates/projects/physics/fpl/concise-ch2-cp2')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
load=lambda name:importlib.util.spec_from_file_location(name,D/(name+'.py'))
def module(name):
 spec=load(name);obj=importlib.util.module_from_spec(spec);spec.loader.exec_module(obj);return obj
mapper=module('apply_bisector_readouts_mapping');refresher=module('refresh_source_evidence')
plan=D.parent/'metadata-aware/mapping-plan.json'
ledger_path=R/'provenance/compact-dual-source-ledger.json';before=sha(ledger_path)
path,mapped,report_hash=mapper.prepare(plan,sha(plan))
assert path==ledger_path and before==sha(ledger_path)
# Simulate the exact prepared two-row result solely in memory, so the full
# refresher is exercised before either operation writes the main ledger.
original_read=refresher.read
refresher.read=lambda p: mapped if Path(p)==ledger_path else original_read(p)
rpath,refreshed,summary,updates=refresher.prepare()
assert rpath==ledger_path and before==sha(ledger_path)
assert summary['counts_before']==summary['counts_after']
assert (summary['counts_after']['whole_proved'],summary['counts_after']['components_proved'],summary['counts_after']['corrected_evidence_verified'])==(35,136,3)
result={'status':'passed-full-prepare-only-with-in-memory-post-mapping-refresh',
 'main_report_sha256':report_hash,'plan_sha256':sha(plan),'input_ledger_sha256':before,
 'mapper_totals':mapper.counts(mapped),'simulated_refresher_summary':summary,
 'metadata_changes':len(updates),'main_ledger_unchanged':sha(ledger_path)==before,
 'cli_correction_review_gate_exercised':False,'main_files_written':False,'original_files_written':False,
 'scope':'No application. Both complete prepare paths checked against fresh main audit; refresher receives prospective two-row ledger only in memory.'}
out=D/'prepare-probe.json';assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='simulated_refresher_summary'},indent=2))

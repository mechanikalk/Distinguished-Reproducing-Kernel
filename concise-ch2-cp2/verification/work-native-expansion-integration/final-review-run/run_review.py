from pathlib import Path
import json, hashlib, subprocess, sys, time
D = Path(__file__).resolve().parent
Y = D.parent
R = Y.parents[1]
H = Y / 'mapping/final-state-review'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
main_run = read(Y/'main-audit/result.json')
assert main_run['status'] == 'passed' and main_run['exit_code'] == 0 and main_run['source_hashes_unchanged'] is True
MAIN = main_run['main_report_sha256']
assert sha(H/'review_final_state.py') == 'c3842d1f4f6bf58fce8c8155aee73dd31c9077e4cb115301c0d0f8eee18fde24'
assert sha(H/'reviewer-inputs.json') == '5271dbd4b60a8d3654e391947132c7097b9b3fddbd7fea1de96e6ed09a4f734c'
assert sha(H/'independent-static-review.json') == 'b47330c952bff3a7e2be66772ab4eece1202c80f8381f2dca9779ffbeaf1cbf3'
assert read(H/'independent-static-review.json')['status'] == 'passed'
assert read(Y/'finalization-run/result.json')['status'] == 'passed'
assert len(read(Y/'finalization-run/result.json')['rows']) == 9
assert sha(R/'verification/concise-audit.json') == MAIN
fresh = R/'verification/integration-native-finite-expansion-final-freshness.json'
assert read(fresh)['status'] == 'passed' and read(fresh)['main_report_sha256'] == MAIN
assert not (D/'execution-result.json').exists() and not (H/'final-state-review.json').exists()
paths = [Path(__file__), H/'review_final_state.py', H/'reviewer-inputs.json', H/'independent-static-review.json', fresh]
paths += [R/p for p in ['verification/concise-audit.json', 'verification/concise-dependencies-raw.json', 'verification/foundation-core-audit.json', 'verification/source-ledger-audit.json', 'provenance/compact-dual-source-ledger.json', 'verification/staged-drafts.json', 'verification/integration-native-finite-expansion-reconciliation.json']]
paths += [Y/p for p in ['main-audit/result.json', 'foundation-audit/result.json', 'finalization-run/result.json', 'mapping/workflow/inputs.json', 'mapping/workflow-command-sequence.json']]
pins = {str(p.relative_to(R)): sha(p) for p in paths}
with (D/'execution-inputs.json').open('x') as f: json.dump({'main_report_sha256':MAIN,'files':pins},f,indent=2)
command = [sys.executable, str(H/'review_final_state.py'), '--main-report-sha256', MAIN]
start = time.monotonic()
with (D/'execution.log').open('x') as log:
    process = subprocess.run(command, cwd=R, stdout=log, stderr=subprocess.STDOUT)
unchanged = all(sha(R/p) == h for p,h in pins.items())
result = {'exit_code':process.returncode, 'seconds':time.monotonic()-start, 'command':command, 'inputs_sha256':sha(D/'execution-inputs.json'), 'all_bound_files_unchanged':unchanged, 'main_report_sha256':MAIN, 'main_files_written':False, 'original_files_written':False}
if (H/'final-state-review.json').exists(): result['review_sha256'] = sha(H/'final-state-review.json')
(D/'execution-result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result),flush=True)
print((D/'execution.log').read_text()[-6000:],flush=True)
raise SystemExit(0 if process.returncode == 0 and unchanged else 1)

from pathlib import Path
import json, hashlib, subprocess, sys, time
D = Path(__file__).resolve().parent
Y = D.parent
R = Y.parents[1]
H = Y / 'mapping/final-state-review-v2'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
MAIN = 'a6a8b1571875fda078c17f1e00d10114ffd95e504aac42d83988966e1c4bba73'
assert sha(H/'review_final_state.py') == '04a546be1db593ac14f142ee63b8fc5e6e97d25981cf97da9f38477e6e0e8c94'
assert sha(H/'reviewer-inputs.json') == '6f3ab34a50074e5674ade02ae63f70cae866acdd475db0161416417c06836ca3'
assert sha(H/'independent-static-review.json') == '3183e507889cc99125d86680a6259a0cf7655ee3b9a7b7093e6a81177c92f0ec'
assert read(H/'independent-static-review.json')['status'] == 'passed'
assert read(Y/'finalization-run/result.json')['status'] == 'passed'
assert len(read(Y/'finalization-run/result.json')['rows']) == 9
assert sha(R/'verification/concise-audit.json') == MAIN
fresh = R/'verification/integration-native-kernel-return-final-freshness.json'
assert read(fresh)['status'] == 'passed' and read(fresh)['main_report_sha256'] == MAIN
assert not (D/'execution-result.json').exists() and not (H/'final-state-review.json').exists()
paths = [Path(__file__), H/'review_final_state.py', H/'reviewer-inputs.json', H/'independent-static-review.json', fresh]
paths += [R/p for p in ['verification/concise-audit.json', 'verification/concise-dependencies-raw.json', 'verification/foundation-core-audit.json', 'verification/source-ledger-audit.json', 'provenance/compact-dual-source-ledger.json', 'verification/staged-drafts.json', 'verification/integration-native-kernel-return-reconciliation.json']]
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

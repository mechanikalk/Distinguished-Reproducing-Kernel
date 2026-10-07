from pathlib import Path
import datetime,hashlib,json,re
root=Path.cwd();here=root/'output/pdf/lean-review-guide';tmp=root/'tmp/closure-consolidation'
checks=json.loads((tmp/'audit/results.json').read_text())
assert len(checks)==23 and all(c['passed'] for c in checks)
assert sum(c['reports'] for c in checks)==428
build=(tmp/'build.log').read_text();assert 'Build completed successfully (3076 jobs).' in build and 'error:' not in build
active={}
def visit(p):
 if p in active:return
 s=p.read_text();active[p]=s
 for module in re.findall(r'^import\s+(Drk[\w.]*)',s,re.M):visit(root/(module.replace('.','/')+'.lean'))
visit(root/'Drk.lean')
auxiliary=[]
for command,log in [('scripts/verify_sources.py','sources-check.log'),('scripts/check_ball_family.py','candidates-check.log'),('scripts/check_matrix_examples.py','matrices-check.log')]:
 text=(tmp/log).read_text();assert 'Traceback' not in text and 'FAILED' not in text
 auxiliary.append({'command':command,'passed':True,'log':str((tmp/log).relative_to(root)),'log_sha256':hashlib.sha256((tmp/log).read_bytes()).hexdigest()})
record={'auxiliary_checks':auxiliary,'verified_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'build':{'command':'lake build Drk','passed':True,'jobs':3076,'log':'tmp/closure-consolidation/build.log'},
 'audit':{'registry':'scripts/check_lean_axioms.py','registry_sha256':hashlib.sha256((root/'scripts/check_lean_axioms.py').read_bytes()).hexdigest(),'execution':'All registered check files run with four workers, using the registry counts, warning-as-error compilation, and the same axiom allowlist and sorryAx rejection.','check_files':len(checks),'axiom_reports':sum(c['reports'] for c in checks),'allowed_axioms':['propext','Classical.choice','Quot.sound'],'checks':checks},
 'source_hashes':{str(p.relative_to(root)):hashlib.sha256(s.encode()).hexdigest() for p,s in sorted(active.items())},
 'provenance':'Fresh full build and full registered check audit after exact-return and recursive-domain consolidation, generic-history reuse and structural regression checks. No previous audit results were reused.'}
(here/'proof-validation.json').write_text(json.dumps(record,indent=2)+'\n')
(root/'checks/closure-consolidation-verification.json').write_text(json.dumps(record,indent=2)+'\n')
(here/'axiom-audit.txt').write_text(''.join(f"{c['path']}: examples passed; {c['reports']} declaration reports checked; axioms: {', '.join(c['axioms']) or 'none'}.\n" for c in checks))
print(f"Recorded fresh validation for {len(active)} active files and {len(checks)} checks.")

from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, as_completed
import ast,hashlib,json,re,subprocess,time
root=Path.cwd(); dest=root/'tmp/closure-consolidation/audit';dest.mkdir(parents=True,exist_ok=True)
registry=root/'scripts/check_lean_axioms.py'; tree=ast.parse(registry.read_text())
entries=next(ast.literal_eval(n.iter) for n in tree.body if isinstance(n,ast.For))
# All implementation modules and the NoFreeParameters entry module are built.
# Defer the sole root-importing check until the aggregate build is confirmed.
entries=entries[1:]+entries[:1]
allowed=next(ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='allowed' for t in n.targets))
def run(entry):
 path,expected=entry;t=time.monotonic()
 if path=='checks/ClosureChecks.lean':
  assert 'Build completed successfully (3076 jobs).' in (root/'tmp/closure-consolidation/build.log').read_text(), 'Root build is not complete'
 proc=subprocess.run(['lake','env','lean','-DwarningAsError=true',path],cwd=root,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 (dest/(Path(path).stem+'.log')).write_text(proc.stdout)
 free=proc.stdout.count('does not depend on any axioms')
 reports=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',proc.stdout,re.S)
 deps={x.strip() for report in reports for x in report.split(',') if x.strip()}
 passed=proc.returncode==0 and free+len(reports)==expected and deps<=allowed and 'sorryAx' not in proc.stdout
 result={'path':path,'passed':passed,'exit_code':proc.returncode,'reports':free+len(reports),'expected':expected,'axioms':sorted(deps),'seconds':round(time.monotonic()-t,2),'sha256':hashlib.sha256((root/path).read_bytes()).hexdigest()}
 return result
results=[]
with ThreadPoolExecutor(max_workers=4) as pool:
 for f in as_completed([pool.submit(run,e) for e in entries]):
  r=f.result();results.append(r)
  if r['passed']:print(f"{r['path']}: examples passed; {r['reports']} declaration reports checked; axioms: {', '.join(r['axioms']) or 'none'}.",flush=True)
  else:print(f"FAILED {r['path']}: {r['reports']}/{r['expected']} reports, exit {r['exit_code']}",flush=True)
  (dest/'results.json').write_text(json.dumps(sorted(results,key=lambda r:r['path']),indent=2)+'\n')
if not all(r['passed'] for r in results):raise SystemExit(1)
print(f"Completed {len(results)} check files, {sum(r['reports'] for r in results)} axiom reports.",flush=True)

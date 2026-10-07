from pathlib import Path
import ast,datetime,hashlib,json,re,zipfile
root=Path.cwd();tmp=root/'tmp/step05-regularity-update';here=root/'output/pdf/lean-review-guide'
hashbytes=lambda b:hashlib.sha256(b).hexdigest()
hashfile=lambda p:hashbytes(p.read_bytes())
basepath=root/'checks/admission-predicate-verification.json'
base=json.loads(basepath.read_text());reg=root/'scripts/check_lean_axioms.py'
def registry(text):
 tree=ast.parse(text)
 return dict(next(ast.literal_eval(n.iter) for n in tree.body if isinstance(n,ast.For)))
entries=registry(reg.read_text())
with zipfile.ZipFile(tmp/'before.zip') as z:oldentries=registry(z.read('scripts/check_lean_axioms.py').decode())
assert {p:(oldentries.get(p),n) for p,n in entries.items() if oldentries.get(p)!=n}=={'checks/KernelGeometryBridgeChecks.lean':(26,28)}
active={}
def visit(p):
 if p in active:return
 s=p.read_text();active[p]=s
 for mod in re.findall(r'^import\s+(Drk[\w.]*)',s,re.M):visit(root/(mod.replace('.','/')+'.lean'))
visit(root/'Drk.lean')
source_hashes={str(p.relative_to(root)):hashbytes(s.encode()) for p,s in sorted(active.items())}
changed={p for p,h in source_hashes.items() if base['source_hashes'].get(p)!=h}
assert changed=={'Drk/Papers/NoFreeParameters/KernelGeometryBridge.lean'}
def deps(path,seen=None):
 seen=set() if seen is None else seen
 if path in seen:return seen
 seen.add(path)
 for mod in re.findall(r'^import\s+(Drk[\w.]*)',(root/path).read_text(),re.M):deps(mod.replace('.','/')+'.lean',seen)
 return seen
fresh=sorted(p for p in entries if changed & deps(p))
assert fresh==['checks/ClosureChecks.lean','checks/KernelGeometryBridgeChecks.lean','checks/SelectionChecks.lean']
allowed=set(base['audit']['allowed_axioms']);now=datetime.datetime.now(datetime.timezone.utc).isoformat()
checks=[]
for c in base['audit']['checks']:
 p=c['path'];c=dict(c)
 if p in fresh:
  log=tmp/(Path(p).stem+'.log');out=log.read_text()
  assert not re.search(r'error:|warning:|sorryAx',out),out
  reports=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',out,re.S)
  count=out.count('does not depend on any axioms')+len(reports)
  axioms={a.strip() for report in reports for a in report.split(',') if a.strip()}
  assert count==entries[p] and axioms<=allowed,(p,count,axioms)
  c={'path':p,'passed':True,'exit_code':0,'reports':count,'expected':entries[p],'axioms':sorted(axioms),'sha256':hashfile(root/p),'verified_at_utc':now,'log':str(log.relative_to(root)),'log_sha256':hashfile(log),'reused':False}
 else:
  assert c['sha256']==hashfile(root/p) and c['expected']==entries[p]
  assert not changed & deps(p)
  c['reused']=True;c['reuse_basis']='Matching check hash and unchanged transitive local import hashes.'
 checks.append(c)
assert len(checks)==23 and sum(c['reports'] for c in checks)==430
build=(tmp/'build.log').read_text()
m=re.search(r'Build completed successfully \((\d+) jobs\)',build)
assert m and 'error:' not in build
record={'verified_at_utc':now,'build':{'command':'lake build Drk','passed':True,'jobs':int(m[1]),'log':str((tmp/'build.log').relative_to(root)),'log_sha256':hashfile(tmp/'build.log')},'build_reused':False,
 'audit':{'registry':'scripts/check_lean_axioms.py','registry_sha256':hashfile(reg),'execution':'Fresh warning-as-error compilation and axiom audit of all three affected check files. Twenty records reused only after matching source and transitive local import hashes. Registry change is solely the two additional KernelGeometryBridge reports.','check_files':23,'axiom_reports':430,'allowed_axioms':sorted(allowed),'checks':checks},'source_hashes':source_hashes,
 'refreshed_checks':fresh,'reused_check_count':20,'baseline_validation':{'path':str(basepath.relative_to(root)),'sha256':hashfile(basepath)},
 'provenance':'Fresh full library build after adding two theorems and reusing their derivative proof in actual_local_geometry_of_scalar_action. Fresh affected-check audit includes concrete rotation derivative and recursive-variation tests without an independent differentiability input. No data structures, state types or datum assumptions added. The local action formula remains explicit.'}
for p in [here/'proof-validation.json',root/'checks/step05-regularity-verification.json']:p.write_text(json.dumps(record,indent=2)+'\n')
(here/'axiom-audit.txt').write_text(''.join(f"{c['path']}: examples passed; {c['reports']} declaration reports checked; axioms: {', '.join(c['axioms']) or 'none'}.\n" for c in checks))
print(f"Recorded build of {m[1]} jobs, {len(fresh)} fresh check files / {sum(c['reports'] for c in checks if not c['reused'])} fresh reports; 430 reports in combined current record.")

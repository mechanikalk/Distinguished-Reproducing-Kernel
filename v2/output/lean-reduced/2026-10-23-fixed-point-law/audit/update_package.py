#!/usr/bin/env python3
"""Refresh the fourth-pass package metadata after successful Lean validation."""
from pathlib import Path
import hashlib,json,difflib,sys,tarfile,subprocess
P=Path(__file__).resolve().parents[1]
S=P/'source'
O=P.parents[2]
sys.path.insert(0,str(S/'scripts'))
from export_papers_lean import imported_modules

def dump(p,v): p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
orig=json.loads((P/'original-source-manifest.json').read_text())
prov=json.loads((P/'provenance.json').read_text())
assert all(sha(O/n)==v['sha256'] for n,v in orig.items())
assert sha(O/prov['manuscript'])==prov['manuscript_sha256']
modules=sorted((S/'Drk').rglob('*.lean'))
paths=[str(p.relative_to(S)) for p in modules]
required={r['module'] for r in json.loads((P/'audit/constant-dependencies-pass4.json').read_text()) if r['required']}
assert {n[:-5].replace('/','.') for n in paths}==required
closure={};external=set()
for p in [S/'Drk.lean',*modules,S/'checks/PaperChecks.lean']:
 local=[]
 for m in imported_modules(p.read_text()):
  q=S/(m.replace('.','/')+'.lean')
  if q.exists():local.append(str(q.relative_to(S)))
  else:
   assert not m.startswith(('Drk','checks')),m
   external.add(m)
 closure[str(p.relative_to(S))]=local
modified=sorted(n for n in orig if (S/n).is_file() and sha(S/n)!=orig[n]['sha256'])
prov.update(modified_retained_source_files=modified,original_sources_unchanged_after_reduction=True,reduction_pass=4)
dump(P/'provenance.json',prov)
patch=''.join(''.join(difflib.unified_diff((O/n).read_text().splitlines(True),(S/n).read_text().splitlines(True),fromfile='original/'+n,tofile='reduced/'+n)) for n in modified)
(P/'original-to-reduced.patch').write_text(patch)
lines=sum(len(p.read_text().splitlines()) for p in modules)
dump(P/'reduction.json',{
 'reduction_pass':4,'local_Drk_modules':len(modules),'local_lean_files':len(modules)+2,
 'first_pass_Drk_modules':141,'first_pass_Drk_lines':28711,'local_Drk_lines':lines,
 'removed_lean_files':sorted(n for n in orig if n.endswith('.lean') and not (S/n).exists()),
 'retained_modules':paths,'local_imports':closure,'external_imports':sorted(external),
 'minimization_level':'Compiled type/proof dependencies of 38 unchanged paper roots, followed by four shared-lemma refactorings; source-only elaboration helpers and full original structures retained.',
 'compiled_proof_dependency_modules':sorted(required),
 'claim_module_count':20,'aggregate_import_count':4,
 'third_pass_changes':'Removed sixteen redundant aggregate imports; replaced five broad tactic imports with one specific NoncommRing import and four explicit mathematical imports; no proof declarations or paper roots changed.',
 'third_pass_external_mathlib_closure_before':3005,
 'third_pass_external_mathlib_closure_after':2337,
 'fourth_pass_changes':'Consolidated state extensionality, unitary norm preservation, inverse section transport, and pair-block action. All 38 paper theorem statements and check roots unchanged.',
 'fourth_pass_previous_declarations':437,'fourth_pass_declarations':433,
 'fourth_pass_previous_lines':5343,
 'fourth_pass_audit':'audit/deduplication-pass4.json'})
manifest={'schema_version':1,'date':'2026-10-23','excludes':['.lake/','__pycache__/','*.pyc','source-manifest.json'],'files':{}}
for p in sorted(S.rglob('*')):
 if not p.is_file() or '.lake' in p.parts or '__pycache__' in p.parts or p.suffix=='.pyc' or p.name=='source-manifest.json':continue
 manifest['files'][str(p.relative_to(S))]={'sha256':sha(p),'bytes':p.stat().st_size}
dump(S/'source-manifest.json',manifest)
subprocess.run([sys.executable,'scripts/verify_sources.py'],cwd=S,check=True)
subprocess.run([sys.executable,'scripts/export_papers_lean.py','--output',str(P/'paper-support-lean.txt')],cwd=S,check=True)
print('Refreshed metadata for',len(modules),'modules and',lines,'lines')

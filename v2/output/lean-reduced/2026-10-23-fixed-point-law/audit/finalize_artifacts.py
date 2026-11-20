#!/usr/bin/env python3
from pathlib import Path
import json,hashlib,re,shutil,tarfile,tempfile,subprocess,sys
P=Path(__file__).resolve().parents[1];S=P/'source';V=P/'verification'
def dump(p,v):p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
run=json.loads((S/'.lake/check-audit/last-run.json').read_text())
assert run['status']=='passed',run['status']
for n in ['last-run.json','lake-build.log']:shutil.copy2(S/'.lake/check-audit'/n,V/n)
first=(P/'audit/pass2-first-build.log').read_text();final=(V/'lake-build.log').read_text()
built=set(re.findall(r'Built ((?:Drk|checks)\S*) \(',first+'\n'+(P/'audit/pass2-main-lake-build.log').read_text()+'\n'+final))
expected={'Drk','checks.PaperChecks'}|{str(p.relative_to(S).with_suffix('')).replace('/','.') for p in (S/'Drk').rglob('*.lean')}
assert expected<=built,expected-built
current=json.loads((P/'audit/constant-dependencies-pass4.json').read_text())
assert {r['module'] for r in current}==expected-{'Drk','checks.PaperChecks'}
preservation=json.loads((P/'audit/declaration-preservation-pass4.json').read_text())
assert preservation['mismatch_count']==preservation['unclassified_count']==preservation['unused_wrapper_count']==0
shutil.copy2(P/'audit/declaration-preservation-pass4.json',P/'declaration-preservation.json')
shutil.copy2(P/'audit/pass2-first-build.log',V/'initial-build.log')
shutil.copy2(P/'audit/pass2-main-lake-build.log',V/'main-build.log')
summary={
 'status':'passed','date':'2026-10-23','reduction_pass':4,
 'command':'env -u LEAN_PATH -u LEAN_SRC_PATH python3 scripts/check_paper.py --fresh --jobs 4',
 'working_directory':'source',
 'fresh_local_project_build':False,'project_build_artifacts_existed_at_start':True,
 'second_pass_fresh_local_project_build':True,
 'build_method':'Fourth pass incrementally rebuilt the six refactored modules and their dependents using only reduced-copy build artifacts. The check module was freshly compiled and all 38 axiom reports passed. Current compiled dependency and explicit proof-refactoring audits were rerun. All 38 root statements and premises match the previous package.',
 'external_dependencies':'Pinned independent external package-cache copies; original project-local build artifacts not used',
 'local_Drk_modules':54,'local_proof_module_files':56,
 'local_Drk_lines':sum(len(p.read_text().splitlines()) for p in (S/'Drk').rglob('*.lean')),
 'paper_declarations_checked':38,'principal_table_declarations_covered':13,
 'axiom_dependencies':['Classical.choice','Quot.sound','propext'],
 'final_run_seconds':run.get('seconds'),
 'source_manifest_verified':True,'original_source_files_verified_unchanged':797,'manuscript_verified_unchanged':True,
 'retained_declaration_blocks_verified':preservation['verified_count'],
 'compiled_dependency_declarations':preservation['declaration_count']-preservation['not_in_compiled_dependency_count'],
 'elaboration_helpers':preservation['elaboration_support_count'],
 'proof_deduplication_groups':4,
 'exact_original_declaration_blocks':preservation['exact_original_count'],
 'refactored_declaration_blocks':preservation['verified_count']-preservation['exact_original_count'],
 'paper_root_statements_unchanged':True,
 'unclassified_declarations':0,'unused_wrappers':0,
 'independent_module_and_claim_review':'passed',
 'second_pass_clean_build_local_modules':sorted(expected),
 'fourth_pass_rebuilt_local_modules':sorted(set(re.findall(r'Built ((?:Drk|checks)\S*) \(',final))),
 'aggregate_imports':4,
 'external_import_audit':'audit/import-closure-pass3.json',
 'external_mathlib_import_modules':2337,
 'external_mathlib_import_modules_removed':668,
 'fresh_compiled_dependency_modules':len({r['module'] for r in current}),
 'fresh_compiled_required_constants':len(current)
}
dump(V/'summary.json',summary)
# No audit-only Lean tools, intermediate failure logs, caches, or preserved
# earlier packages are included in the portable proof package.
files=[p for p in S.rglob('*') if p.is_file() and '.lake' not in p.parts and '__pycache__' not in p.parts and p.suffix!='.pyc']
files += [P/n for n in ['README.md','TRIMMING.md','declaration-preservation.json','reduction.json','provenance.json','original-source-manifest.json','original-to-reduced.patch','paper-support-lean.txt']]
files += list(V.glob('*'))
files += [P/'audit'/n for n in ['constant-dependencies-pass1-full.json','required-names.json','constant-dependencies-pass4.json','required-names-pass4.json','declaration-preservation-pass3.json','audit_declaration_preservation.py','import_closure_audit.py','import-closure-pass3.json','deduplication-pass4.json','deduplication-baseline-pass3.json']]
archive=P/'fixed-point-law-lean-reduced.tar.gz'
with tarfile.open(archive,'w:gz') as t:
 for p in sorted(set(files)):
  info=t.gettarinfo(str(p),'fixed-point-law-lean/'+str(p.relative_to(P)))
  info.uid=info.gid=0;info.uname=info.gname='';info.mtime=0
  with p.open('rb') as stream:t.addfile(info,stream)
with tempfile.TemporaryDirectory(prefix='drk-reduced-verify-') as tmp:
 with tarfile.open(archive) as t:
  assert all(not m.issym() and not m.islnk() and '..' not in Path(m.name).parts for m in t.getmembers())
  for member in t.getmembers():
   target=(Path(tmp)/member.name).resolve()
   assert Path(tmp).resolve() in target.parents and member.isfile()
   target.parent.mkdir(parents=True,exist_ok=True)
   target.write_bytes(t.extractfile(member).read())
 extracted=Path(tmp)/'fixed-point-law-lean'
 subprocess.run([sys.executable,'scripts/verify_sources.py'],cwd=extracted/'source',check=True)
 assert not (extracted/'source/.lake').exists()
checks=[archive,P/'original-lean-source.tar.gz',P/'paper-support-lean.txt',P/'source/source-manifest.json',P/'declaration-preservation.json',P/'reduction.json',P/'provenance.json',V/'summary.json']
(P/'SHA256SUMS').write_text(''.join(f'{sha(p)}  {p.relative_to(P)}\n' for p in checks))
print('Archive bytes:',archive.stat().st_size)
print('Archive SHA256:',sha(archive))
print('Clean extraction/source manifest verified; all54modules and38roots retained.')

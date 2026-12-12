#!/usr/bin/env python3
"""Assemble source-only candidate from exact completed-cohort import contexts.

Does not modify the main source tree, Lake cache, or any frozen package.
The optional artifact compatibility smoke is a distinct stage, not a rebuild.
"""
import ast
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys

HERE = Path(__file__).resolve().parent
R = HERE.parent.parent
J = R / 'verification/work-native-joint-specification'
TOOLCHAIN = Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
CANDIDATE = HERE / 'candidate'

def sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for block in iter(lambda: f.read(1048576), b''):
            h.update(block)
    return h.hexdigest()

def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + '\n')

def imports(text):
    # Nested block comments are removed before reading the initial import header.
    out = []; depth = 0; i = 0
    while i < len(text):
        if text[i:i+2] == '/-': depth += 1; i += 2
        elif depth and text[i:i+2] == '-/': depth -= 1; i += 2
        elif depth: i += 1
        elif text[i:i+2] == '--':
            k = text.find('\n', i); i = len(text) if k < 0 else k
        else: out.append(text[i]); i += 1
    found = []
    for line in ''.join(out).splitlines():
        line = line.strip()
        if not line or line in ('module', 'prelude'): continue
        m = re.fullmatch(r'(?:(?:public|meta)\s+)*import\s+(.+)', line)
        if not m: break
        for name in m.group(1).split():
            assert re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*', name), name
            found.append(name)
    assert found, 'No explicit imports in selected project module'
    return found

CONTEXT_ROOTS = {
 'joint-proof/final-raw-audit-3': ['NativeJointSpecificationCode'],
 'joint-semantic-audit/audit-3': ['NativeJointSpecificationMeaning'],
 'membership/fixed-audit-code3-sidecars': ['NativeJointSpecificationSolutionMembership'],
 'quarter-turn-certificate/audit': ['NativeJointQuarterTurnMeaning'],
 'scalar-model-diagnostic/audit': ['NativeJointRealScalarDiagnostic'],
 'operator-certificate/audit': ['NativeJointOperatorCertificate', 'NativeJointOperatorMeaning'],
 'operator-membership/audit': ['NativeJointOperatorCode', 'NativeJointOperatorMembership'],
 'scalar-reconstruction/reflection-audit': [
     'NativeJointOperatorScalarsCore', 'NativeJointOperatorScalarsQuotient',
     'NativeJointOperatorScalarsCounterexample', 'NativeJointOperatorScalarsMeaning',
     'NativeJointOperatorReflectionCore', 'NativeJointOperatorReflectionQuotient',
     'NativeJointOperatorReflectionMeaning', 'NativeJointOperatorFieldBoundary'],
 'reflection-certificate/audit': ['NativeJointReflectionCertificate',
     'NativeJointReflectionMeaning', 'NativeJointReflectionCode', 'NativeJointReflectionMembership'],
 'operator-cubic/audit': ['NativeJointOperatorCubic'],
}
RAW_ROOTS = [
 'NativeJointSpecificationCode', 'NativeJointOperatorCode', 'NativeJointReflectionCode',
 'NativeJointOperatorScalarsCore', 'NativeJointOperatorScalarsQuotient',
 'NativeJointOperatorScalarsCounterexample', 'NativeJointOperatorReflectionCore',
 'NativeJointOperatorReflectionQuotient', 'NativeJointOperatorFieldBoundary',
 'NativeJointOperatorCubic',
]

def main():
    assert not CANDIDATE.exists(), 'Refuse to overwrite an existing candidate'
    records = [J/'completed-joint-checkpoint.json', J/'completed-operator-construction-checkpoint.json']
    expected_records = ['4cef616a75c745264bbd1a138fb72cc93257e35813427cfc457c776ca11f8cca',
                        '8002eb3aa7372090451885eefe46579425771b6c7ae6ce292eb01435dcf2681f']
    frozen_index = {}; packages = []; verified_count = 0
    for record, expected in zip(records, expected_records):
        assert sha(record) == expected, record
        for label, package in json.loads(record.read_text())['packages'].items():
            manifest = R/package['manifest']; assert sha(manifest) == package['sha256'], manifest
            data = json.loads(manifest.read_text())
            for rel, digest in data['files'].items():
                if isinstance(digest, dict): digest = digest['sha256']
                p = manifest.parent/rel
                assert sha(p) == digest, p
                frozen_index.setdefault(digest, []).append(str(p))
                verified_count += 1
            packages.append({'label': label, 'manifest': str(manifest), 'sha256': sha(manifest),
                             'verified_files': len(data['files'])})
    print(f'Verified {len(packages)} frozen packages / {verified_count} files', flush=True)
    checker = R/'scripts/check_concise.py'
    checker_text = checker.read_text()
    cohort_text = checker_text.split('FINAL_SOURCE_COHORT =',1)[1].split(']',1)[0] + ']'
    main_sources = ast.literal_eval(cohort_text.strip())
    baseline_paths = [R/p for p in main_sources] + [checker, R/'lakefile.lean', R/'lean-toolchain', R/'lake-manifest.json']
    baseline = {str(p):sha(p) for p in baseline_paths}
    contexts = {}; selected = {}; external = {}; conflicts = []
    for rel, roots in CONTEXT_ROOTS.items():
        folder = J/rel; inp = folder/'inputs.json'; result = folder/'result.json'
        assert sha(inp) in frozen_index, ('Unfrozen audit inputs', inp)
        assert sha(result) in frozen_index, ('Unfrozen audit result', result)
        d = json.loads(inp.read_text()); res = json.loads(result.read_text())
        assert res['status'] == 'passed' and res['inputs_sha256'] == sha(inp), result
        paths = [Path(p) for p in d['LEAN_PATH'].split(':') if p]
        if TOOLCHAIN/'lib/lean' not in paths: paths.append(TOOLCHAIN/'lib/lean')
        pins = d['files']; actual = set(json.loads((folder/'imported-modules.json').read_text()))
        contexts[rel] = {'inputs': str(inp), 'inputs_sha256':sha(inp), 'result':str(result),
                         'result_sha256':sha(result), 'roots':roots}
        visited = set()
        def visit(module):
            if module in visited: return
            visited.add(module)
            assert module in actual, (rel, module, 'not audited actual import')
            target = Path(*module.split('.')).with_suffix('.olean')
            artifact = next((p/target for p in paths if (p/target).is_file()), None)
            assert artifact and str(artifact) in pins, (rel,module,'unbound artifact')
            ah = sha(artifact); assert ah == pins[str(artifact)], artifact
            project = module.startswith(('Native', 'Concise.', 'Drk.')) or module in ('Concise','Drk')
            if not project:
                external.setdefault(module, []).append({'context':rel,'artifact':str(artifact),'sha256':ah})
                return
            source = artifact.with_suffix('.lean')
            if str(source) not in pins:
                marker = '/.lake/build/lib/lean/'
                if marker in str(artifact): source = Path(str(artifact).replace(marker,'/')).with_suffix('.lean')
            source_bound = str(source) in pins
            assert source_bound or module.startswith('Drk.'), (rel,module,'unbound source',str(source))
            sh = sha(source)
            if source_bound: assert sh == pins[str(source)], source
            deps = imports(source.read_text())
            item = {'source_sha256':sh,'artifact_sha256':ah,'imports':deps,
                    'source_origin':str(source),'artifact_origin':str(artifact),'context':rel,
                    'source_bound_by_selected_audit': source_bound,
                    'source_scope': 'frozen-audit-bound' if source_bound else 'current-main-source-requires-fresh-build'}
            if module in selected:
                old = selected[module]
                if old['source_sha256'] != sh or old['artifact_sha256'] != ah:
                    conflicts.append({'module':module,'first':old,'other':item})
                old['contexts'].append(rel)
            else:
                item['contexts'] = [rel]
                item['source_snapshot'] = next(iter(frozen_index.get(sh, [])), None)
                item['artifact_snapshot'] = next(iter(frozen_index.get(ah, [])), None)
                selected[module] = item
            for dep in deps: visit(dep)
        for module in roots: visit(module)
    if conflicts:
        write_json(HERE/'source-conflicts.json',conflicts)
        raise RuntimeError(f'{len(conflicts)} source/artifact conflicts; no candidate written')
    # Topological source ordering and actual raw import boundary.
    order = []; seen = set(); active = set()
    def topo(module):
        if module in seen or module not in selected: return
        assert module not in active, ('import cycle',module)
        active.add(module)
        for dep in selected[module]['imports']: topo(dep)
        active.remove(module); seen.add(module); order.append(module)
    for module in sorted(selected): topo(module)
    def closure(roots):
        todo=list(roots); out=set()
        while todo:
            m=todo.pop()
            if m in out: continue
            out.add(m)
            if m in selected: todo.extend(selected[m]['imports'])
        return sorted(out)
    raw_closure = closure(RAW_ROOTS)
    assert not [m for m in raw_closure if m.startswith(('Mathlib','Drk'))]
    CANDIDATE.mkdir(); (CANDIDATE/'Joint').mkdir()
    for module in order:
        item = selected[module]
        relpath = Path('Joint')/(module+'.lean') if module.startswith('Native') else Path(*module.split('.')).with_suffix('.lean')
        dest=CANDIDATE/relpath; dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(item['source_snapshot'] or item['source_origin'],dest)
        assert sha(dest)==item['source_sha256']
        item['candidate_source']=str(relpath)
        if module.startswith(('Concise.','Drk.')):
            current=R/Path(*module.split('.')).with_suffix('.lean')
            item['main_source_matches']=current.is_file() and sha(current)==item['source_sha256']
            assert item['main_source_matches'], ('Main source conflict',module)
    full_roots = sorted({m for roots in CONTEXT_ROOTS.values() for m in roots})
    for name,roots,comment in [('NativeJointRaw',RAW_ROOTS,'Raw checking and generated operator algebra; no Mathlib or Drk imports.'),
                               ('NativeJoint',['NativeJointRaw']+full_roots,'Completed joint specification, semantic bridges, and solution membership.')]:
        (CANDIDATE/'Joint'/f'{name}.lean').write_text('/- '+comment+' -/\n' + ''.join('import '+m+'\n' for m in dict.fromkeys(roots)))
    native=sorted(m for m in selected if m.startswith('Native'))+['NativeJointRaw','NativeJoint']
    lake='''import Lake
open Lake DSL

package native_joint_candidate where
  moreLeanArgs := #["-DwarningAsError=true"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.29.1"

lean_lib Drk where
  globs := #[.submodules `Drk]

lean_lib Concise where
  globs := #[.submodules `Concise]

@[default_target]
lean_lib NativeJoint where
  srcDir := "Joint"
  roots := #[`NativeJoint]
  globs := #[
'''+',\n'.join('    .one `'+m for m in native)+']\n'
    (CANDIDATE/'lakefile.lean').write_text(lake)
    shutil.copyfile(R/'lean-toolchain',CANDIDATE/'lean-toolchain')
    lake_manifest=json.loads((R/'lake-manifest.json').read_text());lake_manifest['name']='native_joint_candidate'
    write_json(CANDIDATE/'lake-manifest.json',lake_manifest)
    assert all(sha(p)==h for p,h in baseline.items()), 'Main changed during preparation'
    write_json(HERE/'main-preservation.json',{'status':'unchanged','files':baseline,'main_source_count':len(main_sources)})
    write_json(HERE/'import-manifest.json',{'status':'source-candidate-prepared','scope':'completed frozen packages only',
        'records':{str(p):sha(p) for p in records},'packages':packages,'contexts':contexts,'modules':selected,
        'external_direct_imports':external,'topological_order':order,'raw_roots':RAW_ROOTS,'raw_import_closure':raw_closure,
        'full_roots':full_roots,'candidate_files':{str(p.relative_to(CANDIDATE)):sha(p) for p in CANDIDATE.rglob('*') if p.is_file()},
        'prepare_helper_sha256':sha(__file__), 'main_written':False,'original_written':False})
    print(json.dumps({'status':'prepared','project_modules':len(selected),'native_modules':len(native)-2,
        'Concise_modules':sum(m.startswith('Concise.') for m in selected),'Drk_modules':sum(m.startswith('Drk.') for m in selected),
        'raw_closure':len(raw_closure),'source_bytes':sum(p.stat().st_size for p in CANDIDATE.rglob('*.lean'))},indent=2))

if __name__=='__main__': main()

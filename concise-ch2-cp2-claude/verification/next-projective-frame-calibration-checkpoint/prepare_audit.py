from pathlib import Path
import json,re,hashlib
D=Path(__file__).parent;P=Path('/private/tmp/CH2FrameExtensionIntegration');ns='Concise.ProjectiveFrameCalibrationDraft'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
text=(D/'Concise/ProjectiveFrameCalibrationDraft.lean').read_text()
source=[]
for m in re.finditer(r'^(def|theorem)\s+(\w+)',text,re.M):
 start=m.start();end=text.find(':=',start);header=text[start:end].rstrip()
 source.append({'name':ns+'.'+m[2],'kind':m[1],'line':text[:start].count('\n')+1,'source_header':header,'source_header_sha256':hashlib.sha256(header.encode()).hexdigest()})
(D/'source-signatures.json').write_text(json.dumps({'count':len(source),'rows':source},indent=2)+'\n')
(D/'Signatures.lean').write_text('import '+ns+'\n'+'\n'.join('#check '+r['name']+'\n#print axioms '+r['name'] for r in source)+'\n')
base=json.loads((P/'main-route-config.json').read_text())[0]
forbidden=base['forbidden']+[f'Concise.FrameCompletionExtension.{op}_auxiliary_independent' for op in ['add','neg','sub','mul','power']]
prefix=base['forbidden_prefixes']
normal=[ns+'.calibration_decomposition',ns+'.coefficients_nonzero',ns+'.normalize_fourth_point']
existence=normal+[ns+'.normalization_atoms','Concise.FrameCompletionExtension.extension','Concise.FrameCompletionExtension.replace_inverse','Concise.FrameCompletionExtension.auxiliaryFrame_transport','Concise.FrameCompletionExtension.extension_fixes_numberLine']
transport=existence+[ns+'.calibrated_equivalence_exists','Concise.CarriedArithmetic.construction_transport','Concise.CarriedArithmetic.join_transport','Concise.CarriedArithmetic.meet_transport','Concise.ProjectiveArithmetic.join_unique','Concise.ProjectiveArithmetic.meet_unique']
specs=[]
for suffix,req in [('normalize_fourth_point',normal[:-1]),('calibrated_equivalence_exists',existence),('construction_independent',transport),*[(op+'_independent',transport+[ns+'.construction_independent']) for op in ['add','neg','sub','mul','power']],('calibrated_iff_of_equivalent',['Concise.ProjectiveArithmetic.incident_equivalent','Concise.ProjectiveArithmetic.equivalent_cross','Concise.ProjectiveArithmetic.equivalent_nonzero'])]:
 specs.append({'root':ns+'.'+suffix,'required':req,'forbidden':forbidden,'forbidden_prefixes':prefix,'forbidden_name_fragments':[]})
(D/'route-config.json').write_text(json.dumps(specs,indent=2)+'\n')
audit=(P/'Audit.lean').read_text().split('open Lean Elab Command ConciseAuditMemo in\nrun_cmd do')[0].replace('import Concise.FrameCompletionExtension','import '+ns)
audit+='''open Lean Elab Command ConciseAuditMemo in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    if env.header.moduleNames[idx]! == `'''+ns+''' then names := names.push name
  let graph := buildGraph env names
  for n in graph.names do
    if (direct env n).kind == "missing" then throwError "Missing dependency {n}"
  let memo := collectAll graph
  let mut rows : Array Json := #[]
  for n in names do
    let axs := (← collectAxioms n).qsort Name.lt
    unless axs == sorted memo n do throwError "Axiom mismatch {n}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "Unexpected axiom {n}:{ax}"
    rows := rows.push (Json.mkObj [("name",toJson n.toString),
      ("axioms",toJson (axs.map Name.toString)),("kind",toJson (direct env n).kind)])
  IO.FS.writeFile "'''+str(D/'owned-axioms.json')+'''" (Json.arr rows).pretty
  let mut routes : Array Json := #[]
'''
arr=lambda a:'#['+', '.join('`'+n for n in a)+']'
strarr=lambda a:'#['+', '.join(json.dumps(n) for n in a)+']'
for i,spec in enumerate(specs):
 audit+=f'''  do
    let root := `{spec['root']}
    let required := {arr(spec['required'])}
    let forbidden := {arr(spec['forbidden'])}
    let prefixes : Array String := {strarr(spec['forbidden_prefixes'])}
    let g := buildGraph env #[root]
    for n in forbidden do
      unless (env.checked.get.find? n).isSome do throwError "Unknown forbidden name {{n}}"
      if g.names.contains n then throwError "Forbidden dependency {{root}} -> {{n}}"
    for n in g.names do
      if prefixes.any (fun p => n.toString.startsWith p) then throwError "Forbidden prefix {{root}} -> {{n}}"
    let mut paths{i} : Array Json := #[]
    for target in required do
      let path := pathTo g root target
      unless !path.isEmpty do throwError "Missing required route {{root}} -> {{target}}"
      paths{i} := paths{i}.push (Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))])
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("required",Json.arr paths{i}),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("forbidden_prefixes_absent",toJson prefixes),
      ("dependency_count",toJson g.names.size),("axioms",toJson ((sorted memo root).map Name.toString)),("passed",toJson true)])
'''
audit+='  IO.FS.writeFile '+json.dumps(str(D/'routes.json'))+' (Json.arr routes).pretty\n  logInfo m!"Checked {names.size} owned declarations and {routes.size} routes"\n'
(D/'Audit.lean').write_text(audit)
# Record all physical inherited artifacts actually present, excluding this module.
files={}
for p in (D/'Concise').iterdir():
 if p.suffix not in ['.olean','.ilean'] or p.stem=='ProjectiveFrameCalibrationDraft':continue
 assert not p.is_symlink();original=P/'Concise'/p.name;assert original.is_file() and sha(p)==sha(original)
 files[str(p.relative_to(D))]=sha(p)
(D/'dependency-inputs.json').write_text(json.dumps({'mode':'Physical private copies of canonical-extension prefix; no mutable main Concise fallback needed. Existing readonly Drk/Mathlib paths retained.','parent_manifest':str(P/'manifest.json'),'parent_manifest_sha256':sha(P/'manifest.json'),'files':files},indent=2)+'\n')
print('prepared',len(source),'source queries',len(specs),'routes',len(files),'physical inherited artifacts')

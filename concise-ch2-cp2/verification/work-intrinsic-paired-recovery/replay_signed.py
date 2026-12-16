"""Check the combined proof closure from source, including universal finite-depth recording.
Run inside this directory in the original verification layout. Local oleans are ignored."""
import zipfile
from pathlib import Path
import sys,hashlib,subprocess,re,json
here=Path(__file__).resolve().parent
root=here
prev=root.parent/'work-intrinsic-script-limits'
state='Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.'
ns=state+'Joint.'
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
pins={prev/'checkpoint.json':'9b67397c2ff62939ef64102ae8564c3427a657a417e0014e969cebd8e7f501fa',
      prev/'TurnAdjoint.olean':'c69e99434ac0eb7bf6afc2d90494ff1ca1f4b1abc0493ec0d521d6c70a4692ac',
      prev.parent/'work-intrinsic-phase-growth'/'GrowthModel.olean':'a6066d55e461e571a511da5bc1b6de5fb29aeee59419f8629af700d1992cecc8'}
for p,d in pins.items():
    if sha(p)!=d: raise RuntimeError(p)
for p,d in json.loads((prev/'checkpoint.json').read_text())['local_files'].items():
    if sha(prev/p)!=d: raise RuntimeError(p)
if sha(root/'forbidden.txt')!=sha(prev/'forbidden.txt'): raise ValueError('changed exclusions')
runner=(root/'run_joint.py').read_text()
mods=(root/'growth-modules.txt').read_text().splitlines()
mods+=re.search(r"^extra='([^']+)'\.split\(\)",runner,re.M)[1].split()
mods+=['fold/JointFold','fold/JointOrthogonal']
baseline=root/'JointAdjoints.zip'
if sha(baseline)!='a9d0a7882258bf6f629c3e771e80e4b779ba1af2c56c7d47db42572f69beb374':
    raise ValueError('baseline archive')
with zipfile.ZipFile(baseline) as z:
    read=lambda s:z.read('work-intrinsic-joint-adjoints/'+s)
    imports=set(json.loads(read('joint-imports.json'))['modules'])
    old=[json.loads(read(p)) for p in ('joint-audit.json','fold/audit.json')]
    for f in [m+'.lean' for m in mods]+['GrowthReplay.txt','growth-modules.txt','run_joint.py','forbidden.txt']:
        if read(f)!=(root/f).read_bytes(): raise ValueError('changed source '+f)
oldterms=set.union(*(set(r['terms']) for r in old))
inherited=sorted({t['name'] for r in old for t in r['rows']})
if len(mods)!=406 or len(inherited)!=1557 or len(oldterms)!=15610: raise ValueError('baseline')
fresh='ContactCollision ContactDegree ContactLabels ContactThree ContactSelect ContactFibre ContactMinimum ContactIncidence ContactLeast ContactPhase ContactOperators ContactSelectionEntry ContactCentre'.split()
mods+=fresh
contact=root/'ContactSelection.zip'
if sha(contact)!='73e2eb5ed6db81d058cedfd043cf8bd1a6d8698924a417c226d3c5d8c26dfafc':
    raise ValueError('contact archive')
with zipfile.ZipFile(contact) as z:
    read=lambda s:z.read('work-intrinsic-contact-selection/'+s)
    old_contact=json.loads(read('contact-audit.json'))
    if old_contact['trust'] or old_contact['imports'] or not old_contact['control_rejected']:
        raise ValueError('previous replay')
    for f,d in old_contact['sources'].items():
        if read(f)!=(root/f).read_bytes() or sha(root/f)!=d:
            raise ValueError('changed source '+f)
if not oldterms<=set(old_contact['terms']): raise ValueError('prior terms')
oldterms=set(old_contact['terms'])
inherited=sorted(set(inherited)|set(old_contact['declared_roots']))
if len(mods)!=419 or len(inherited)!=1616 or len(oldterms)!=15671: raise ValueError('prior closure')
fresh='SignedDiagGap SignedDiagSkew SignedDiagBatch SignedDiagRadius SignedDiagNegative SignedDiagPair SignedDiagCommute SignedDiagSymmetry SignedDiagBinary SignedDiagConserve SignedDiagSelect SignedDiagRaw SignedDiagNative SignedDiagSigns SignedDiagCycle SignedDiagEntry'.split()
if imports.intersection(fresh): raise ValueError('module collision')
if {m+'.lean' for m in mods+fresh}!={str(p.relative_to(root)) for p in root.rglob('*.lean')}:
    raise ValueError('unexpected sources')
parts=['import TurnAdjoint\nimport GrowthModel\nimport Lean\n']
byfile={}
seen={'TurnAdjoint','GrowthModel'}
for m in mods+fresh:
    src=(root/(m+'.lean')).read_text()
    imports=re.findall(r'^import (.+)',src,re.M)
    if not imports or not set(imports)<=seen: raise ValueError((m,set(imports)-seen))
    seen.add(m.replace('/','.'))
    if m in fresh:
        local=re.findall(r'^(?:def|theorem) (sd_\w+)',src,re.M)
        if not local or sorted(local)!=sorted(re.findall(r'^#print axioms (\w+)',src,re.M)):
            raise ValueError('missing #print axioms in '+m)
        if re.search(r'\b(sorry|axiom|admit|unsafe|partial|native_decide|implemented_by|extern)\b',src):
            raise ValueError('unexpected token in '+m)
        byfile[m]=[ns+x for x in local]
    parts.append(re.sub(r'^(?:import [^\n]*\n)+','',src))
decls=sum(byfile.values(),[])
if len(decls)!=77 or len(set(decls))!=77: raise ValueError('inventory')
audit=(root/'GrowthReplay.txt').read_text()
def splice(a,b,body):
    global audit
    i=audit.index(a)
    j=audit.index(b,i)
    audit=audit[:i]+body+'\n'+audit[j:]
def names(xs):
    return ', '.join('`'+x for x in xs)
cases=''.join('    if ['+names(xs)+'].any (fun u => u.isPrefixOf n) then some `'+m+' else\n'
              for m,xs in byfile.items())
splice('private def source?', 'private def forbidden ', '''
private def source? (env : Environment) (n : Name) : Option Name := do
  let some i := env.getModuleIdxFor? n |
'''+cases+'''    some `PriorJointSources
  return env.header.moduleNames[i]!
''')
splice('private def mixedRoot :=','private def forbiddenDirect',
    'private def mixedRoot := `'+ns+'sd_raw_build\nprivate def directRoot := `'+ns+'sd_sign_iff\n')
splice('  let mods : Array Name','  let blocked ←','  let mods : Array Name := #['+names(fresh)+']')
extra=['Concise.FieldModel.'+x for x in ('early_constructed','verify_proof','early_complex','record_temperature')]
extra+=[state+'Range.record_early',state+'Release.record']
splice('  let (input, owners) ←','  let proofNames :=','''
  let inherited := ("'''+ ' '.join(inherited) +'''".splitOn " ").map String.toName
  unless inherited.length == 1616 do throwError "Missing inherited inputs"
  let (input, owners) ← collectChecked env (types.keys ++ previous ++ inherited ++ ['''+names(extra)+''']) blocked false
  let (core, _) ← collectChecked env [directRoot] blocked true
  let (mixed, _) ← collectChecked env [mixedRoot] blocked true
  let examples : List Name := ['''+names([ns+'sd_cycle_real',ns+'sd_gap_example',ns+'sd_entry_exists',ns+'sd_entry_miss'])+''']
  let general := types.keys.filter fun n => !(examples.any fun ex => ex.isPrefixOf n)
  unless general.length == 73 do throwError "Unexpected general inventory"
  let (_, _) ← collectChecked env general blocked true''')
audit=audit.replace('  unless report.compress.length > 0 do throwError "Bad inventory"',
                    '  IO.println ("SIGNED_REPORT " ++ report.compress)')
audit=audit.replace('One closed path to full invariance and growth uses','The adjoint signs use')
audit=audit.replace('the two-step criterion uses','the incidence construction uses')
audit+='''
  -- Check a universal finite-depth instance for each original theorem, including the recording rule.
  let mut kernel := checked.toKernelEnv
  let rule := `'''+ns+'''contact_register
  let some (.thmInfo fv) := kernel.find? rule | throwError "Missing finite recording theorem"
  unless fv.levelParams.isEmpty do throwError "Unexpected finite recording universes"
  let mut count := 0
  for n in input.keys.toArray.qsort Name.lt do
    let some (.thmInfo v) := kernel.find? n | continue
    let arg := mkConst n (v.levelParams.map Level.param)
    let ty := (fv.type.bindingBody!.instantiate1 v.type).bindingBody!.instantiate1 arg
    let mut body := ty
    for i in [:4] do
      unless body.isForall do throwError s!"Missing finite recording binder for {n}"
      if i == 2 then
        unless body.bindingDomain!.isAppOfArity `'''+state+'''WholeComparison 2 &&
            body.bindingDomain!.appArg! == mkBVar 0 &&
            body.bindingDomain!.appFn!.appArg! == mkBVar 1 do
          throwError "Unexpected condition"
      if i == 3 then
        unless body.bindingDomain!.isConstOf `Nat do throwError "Expected finite depth"
      body := body.bindingBody!
    unless body.isAppOfArity `'''+ns+'''fold_record 4 && body.appArg! == v.type &&
        body.appFn!.appArg! == mkBVar 0 && body.appFn!.appFn!.appArg! == mkBVar 2 &&
        body.appFn!.appFn!.appFn!.appArg! == mkBVar 3 do
      throwError s!"Bad finite recording attribution for {n}"
    let decl : Declaration := .thmDecl {
      name := Name.num `ReversalChecked.allDepths count
      levelParams := v.levelParams
      type := ty
      value := mkApp2 (mkConst rule) v.type arg }
    match kernel.addDeclCore 0 decl none with
    | .ok after => kernel := after
    | .error ex => throwError s!"Finite recording rejected for {n}: {← ex.toMessageData {} |>.toString}"
    count := count + 1
  unless count == allProofs && kernel.constants.toList.length == checked.constants.toList.length + count do
    throwError "Incomplete finite recording"
  IO.println s!"Verified {count} finite-depth memberships each universally under WholeComparison"
'''
parts.append(audit)
source='\n'.join(parts)
digest=hashlib.sha256(source.encode()).hexdigest()
print('Combined input',digest,flush=True)
if '--check-only' in sys.argv:
    source='\n'.join(parts[:-1])
ret=subprocess.run(['sh','lean.sh','-s','131072','--stdin'],input=source,text=True,
                   stdout=subprocess.PIPE,stderr=subprocess.STDOUT,cwd=prev)
out=[]
reports=[]
for line in ret.stdout.splitlines():
    if line.startswith('SIGNED_REPORT '):
        reports.append(json.loads(line[len('SIGNED_REPORT '):]))
    elif 'does not depend on any axioms' not in line:
        print(line)
        out.append(line)
ret.check_returncode()
if any("'"+n+"' does not depend on any axioms" not in ret.stdout for n in decls):
    raise ValueError('missing source checks')
if '--check-only' in sys.argv:
    print('All new declarations checked',len(decls))
    sys.exit(0)
r,=reports
if '--save' in sys.argv:
    (here/'.last-signed-report').write_text(json.dumps(r,ensure_ascii=False))
roots={t['name'] for t in r['rows']}
if r['trust'] or r['imports'] or r['theorems']!=71 or set(decls)!=roots or len(r['rows'])!=77:
    raise ValueError('root mismatch')
for t in r['rows']:
    if t['name'] not in byfile[t['module']]: raise ValueError('incorrect ownership '+t['name'])
if any(t['axioms'] for t in r['rows']) or 'Corrupted proof rejected' not in out:
    raise ValueError('kernel checks')
for stage in ('verified-bit','first-step and all radial fixed-state'):
    if f"Verified {r['proofs']} {stage} memberships" not in ret.stdout: raise RuntimeError(stage)
if oldterms-set(r['terms']): raise ValueError('missing earlier terms '+str(sorted(oldterms-set(r['terms']))[:8]))
if f"Verified {r['proofs']} finite-depth memberships each" not in ret.stdout: raise ValueError('recording')
r.update(declared_roots=sorted(decls),prior_names=len(inherited),prior_terms=len(oldterms),new_terms=sorted(set(r['terms'])-oldterms),
         replay_input=digest,control_rejected=True,memberships=[s for s in out if ' memberships each ' in s],
         sources={f:sha(root/f) for f in [m+'.lean' for m in mods+fresh]+[
             'replay_signed.py','ContactSelection.zip','replay_contact.py','GrowthReplay.txt','growth-modules.txt','run_joint.py','forbidden.txt','JointAdjoints.zip']})
if '--save' in sys.argv:
    (here/'signed-audit.json').write_text(json.dumps(r,indent=2,ensure_ascii=False)+'\n')
    (here/'signed-replay.log').write_text('Combined input '+digest+'\n'+'\n'.join(out)+'\n')
elif json.loads((here/'signed-audit.json').read_text())!=r:
    raise ValueError('saved replay differs')

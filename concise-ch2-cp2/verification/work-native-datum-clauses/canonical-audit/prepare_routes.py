from pathlib import Path
import json
D=Path(__file__).resolve().parent;N=D.parent
read=lambda p:json.loads(p.read_text())
mods=read(N/'canonical-source-cohort.json')['new_modules']
def ren(n):
 for m in mods:
  prefix='_private.'+m.removeprefix('Concise.')+'.'
  if n.startswith(prefix):return '_private.'+m+'.'+n[len(prefix):]
 return n
def relocate(x):
 if isinstance(x,str):return ren(x)
 if isinstance(x,list):return [relocate(v) for v in x]
 if isinstance(x,dict):return {ren(k):relocate(v) for k,v in x.items()}
 return x
specs=relocate(read(N/'root-module-audit/route-specs.json'))
gates=relocate(read(N/'root-module-audit/all-owned-route-gates.json'))
old=read(N/'root-module-audit/old-frame-theorems.json')
fixed=['Concise.NativeCompanionCore.certificate','Concise.NativeCompanionCore.accepted','Concise.NativeCompanionMembership.code','Concise.NativeCompanionMembership.code_accepted']
prototype=read(D/'expected-prototype-variants.json')
for row in prototype:
 n=row['name']
 if n not in gates:gates[n]={'forbidden':sorted(old+fixed+['sorryAx']),'diagnostic_expected_present':[],'forbidden_prefixes':['Drk.','Concise.NativeCompanionCore.','Concise.NativeCompanionMeaning.','Concise.NativeCompanionMembership.'],'fixed_certificate_independence':True}
# Preserve the stronger proved generic dependency directions module by module.
for row in prototype:
 g=gates[row['name']];m=row['module']
 if m=='Concise.NativeUniquePairSemantics':g['forbidden_prefixes']+=['Concise.NativeUniquePairCodecs.']
 if m=='Concise.NativeUniquePairCodecs':g['forbidden_prefixes']+=['Concise.NativeUniquePairSemantics.']
def add(root,direct=(),required=(),external=()):
 g=gates[root]
 specs[root]={'group':'native-datum-clauses','required':sorted(set(direct)|set(required)),'direct_body':sorted(direct),'external_required':sorted(external),'forbidden':g['forbidden'],'forbidden_prefixes':g['forbidden_prefixes'],'diagnostic_only':False,'diagnostic_expected_present':[]}
for row in read(N/'unique/audit/routes.json')['routes']:
 add(row['root'],row['direct_body'],row['required'],row['external_required'])
I='Concise.NativeIdealSemantics.';K='Concise.NativeUniquePairCodecs.';C='Concise.NativeUniquePairCore.'
add(I+'check_sound',['Concise.NativeGeometrySemantics.checkEq_sound',I+'eval_combination_zero',I+'eval_difference'])
add(I+'eval_combination_zero',[I+'eqHolds_cons'])
add(K+'checkCode',[K+'decodeProblem',K+'decodeCertificate',C+'check'],read(N/'codecs/checkCode-route.json')['required'])
add(K+'checkCode_decoded',required=[K+'checkCode',K+'decodeProblem',K+'decodeCertificate',C+'check'])
add(K+'checkCode_problem',required=[K+'checkCode_decoded',K+'decodeProblem_encode',C+'check'])
add(K+'decodeProblem_encode',required=[K+'encodeProblem',K+'decodeProblem'])
add(K+'decodeCertificate_encode',required=[K+'encodeCertificate',K+'decodeCertificate'])
add(C+'check',[C+'wellScoped',C+'checkExistence','Concise.NativeIdealCore.check'])
add(C+'wellScoped',required=['Concise.NativeGeometryCore.independent',C+'scopeTerms'])
add(C+'checkExistence',required=[C+'substitute','Concise.NativeIdealCore.check'])
for file,data in [('full-route-specs.json',specs),('all-owned-route-gates.json',gates)]:
 (D/file).write_text(json.dumps(data,indent=2)+'\n')
print(len(specs),'full routes;',len(gates),'all-owner gates')

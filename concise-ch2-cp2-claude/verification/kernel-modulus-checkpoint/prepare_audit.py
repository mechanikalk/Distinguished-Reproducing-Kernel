from pathlib import Path
import json,re
D=Path(__file__).resolve().parent;S=Path('/private/tmp/CH2NextLogDomain')
def rename(s):return s.replace('Concise.LogDomainDraft','Concise.LogarithmDomain').replace('Concise.GuardedModulusDraft','Concise.KernelModulus')
prefix=(S/'Audit.lean').read_text().split('open Lean Elab Command ConciseAuditMemo in\nrun_cmd do')[0].replace('import LogDomain','import Concise.KernelModulus')
routes=json.loads((S/'route-config.json').read_text())
print('original config',type(routes).__name__)
if isinstance(routes,dict):routes=routes['routes']
groutes=json.loads((S/'guarded-route-config.json').read_text())['routes']
# The frozen initial config uses root/required/forbidden lists.
for r in routes:r.setdefault('forbidden',[])
for r in routes:
 if r['root'].endswith('compact_missing_log_guard'):r['forbidden'].append('Real.log_zero')
routes=json.loads(rename(json.dumps(routes+groutes)))
(D/'route-config.json').write_text(json.dumps({'global_forbidden_name_fragments':['MetricFromKernel','CH2Distance'],'routes':routes},indent=2)+'\n')
def arr(ns):return '#['+','.join('`'+n for n in ns)+']'
spec=',\n'.join(' (`'+r['root']+','+arr(r['required'])+','+arr(r['forbidden'])+')' for r in routes)
body=(S/'GuardedAudit.lean').read_text().split('open Lean Elab Command ConciseAuditMemo in\nrun_cmd do')[1].split('set_option pp.universes true')[0]
a=body.index(' let specs :');b=body.index(' let mut routeRows',a)
body=body[:a]+' let specs : Array (Name × Array Name × Array Name) := #[\n'+spec+']\n'+body[b:]
body=body.replace('if env.header.moduleNames[idx]! == `GuardedModulus then names := names.push n','if #[`Concise.LogarithmDomain,`Concise.KernelModulus].contains env.header.moduleNames[idx]! then names := names.push n')
body=body.replace('unless names.size ≥ 6','unless names.size == 30').replace('/private/tmp/CH2NextLogDomain/guarded-owned-axioms.json',str(D/'owned-axioms.json')).replace('/private/tmp/CH2NextLogDomain/guarded-routes.json',str(D/'routes.json'))
inv=[]
for f in ['source-inventory.json','guarded-source-inventory.json']:inv+=json.loads(rename((S/f).read_text()))
for r in inv:r['path']='Concise/LogarithmDomain.lean' if '.LogarithmDomain.' in r['name'] else 'Concise/KernelModulus.lean'
(D/'source-inventory.json').write_text(json.dumps(inv,indent=2)+'\n')
(D/'Audit.lean').write_text(prefix+'open Lean Elab Command ConciseAuditMemo in\nrun_cmd do'+body+'set_option pp.universes true\n'+''.join('#check @'+r['name']+'\n' for r in inv))
# Raw expression snapshots in separate import environments. Names of binders and universe parameters retained after literal namespace replacement; only metadata wrappers are omitted.
ex=(Path('/private/tmp/CH2RadialLogIntegration/CanonicalExport.lean')).read_text()
a=ex.index('def normName');b=ex.index('\ndef levelJson',a)
ex=ex[:a]+'''def normName (n : Name) : Name :=
  ((n.toString.replace "Concise.LogDomainDraft" "Concise.LogarithmDomain").replace
    "Concise.GuardedModulusDraft" "Concise.KernelModulus").toName
'''+ex[b:]
ex=ex.replace('RadialExport','KernelExport').replace('toJson n.toString]','toJson (normName n).toString]')
ex=ex.replace('| .lam _ t b bi => Json.arr #[toJson "lam",','| .lam n t b bi => Json.arr #[toJson "lam", toJson (normName n).toString,')
ex=ex.replace('| .forallE _ t b bi => Json.arr #[toJson "forall",','| .forallE n t b bi => Json.arr #[toJson "forall", toJson (normName n).toString,')
ex=ex.replace('| .letE _ t v b nd => Json.arr #[toJson "let",','| .letE n t v b nd => Json.arr #[toJson "let", toJson (normName n).toString,')
for stem,im,mods,out in [('DraftExport','GuardedModulus','`LogDomain,`GuardedModulus','draft-raw.json'),('CanonicalExport','Concise.KernelModulus','`Concise.LogarithmDomain,`Concise.KernelModulus','canonical-raw.json')]:
 t=ex.replace('import Concise.RadialLogReadouts','import '+im).replace('#[`Concise.RadialLogReadouts]','#[%s]'%mods).replace('/private/tmp/CH2RadialLogIntegration/canonical-raw.json',str(D/out))
 (D/(stem+'.lean')).write_text(t)
print('prepared',len(inv),'signatures',len(routes),'routes')

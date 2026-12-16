from pathlib import Path
from fractions import Fraction
import hashlib,json,re
D=Path(__file__).resolve().parent;R=D.parents[2]
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
orig=R/'Drk/Papers/NoFreeParameters/CompactCubicSections.lean';os=orig.read_text();ns=(D/'NativeCompactInterpolation.lean').read_text()
a=os.split('private def interpolationMatrix',1)[1].split('!![',1)[1].split(']',1)[0]
b=ns.split('def interpolationRat',1)[1].split(':= vec10',1)[1].split('def interpolationMatrix',1)[0]
left=[[Fraction(x.strip()) for x in r.split(',')] for r in a.split(';')]
right=[[Fraction(x) for x in re.findall(r'-?\d+(?:/\d+)?',row)] for row in re.findall(r'\(vec10 ([^\n]*)',b)]
assert left==right and len(left)==10 and all(len(r)==10 for r in left)
pins={str(orig):sha(orig),str(Path(__file__)):sha(__file__)};rows=[]
for m,n in [('NativeCompactInterpolation','0004'),('NativeCompactKernelSpan','0002')]:
 p=D/'builds'/m/n;r=json.loads((p/'result.json').read_text());i=json.loads((p/'inputs.json').read_text());s=D/(m+'.lean');o=D/(m+'.olean')
 assert r['status']=='passed' and r['exit_code']==0 and r['inputs_unchanged']
 assert sha(s)==r['source_sha256']==i['source_sha256']==sha(i['source_snapshot'])
 assert sha(o)==r['artifact_sha256']==sha(r['artifact'])
 assert sha(i['command'][0])==i['compiler_sha256']
 assert sha(p/'inputs.json')==r['inputs_sha256'] and sha(p/'output.log')==r['output_log_sha256']
 for path,h in r['dependencies'].items():assert sha(path)==h; pins[path]=h
 for path in [s,o,p/'result.json',p/'inputs.json',p/'output.log',Path(i['source_snapshot']),Path(i['command'][0]),Path(r['artifact'])]:pins[str(path)]=sha(path)
 rows.append({'module':m,'source':str(s),'source_sha256':sha(s),'artifact':str(o),'artifact_sha256':sha(o),'selected_result':str(p/'result.json'),'result_sha256':sha(p/'result.json'),'seconds':r['seconds']})
report={'status':'strict-builds-and-original-numeric-data-comparison-passed','modules':rows,'reviewed_files':dict(sorted(pins.items())),'data_provenance':{'original_source':str(orig),'original_source_sha256':sha(orig),'table_entries':100,'all_entries_exact_rational_match':True,'probe_rule':'The original ordered degree pairs divided by 8, copied as rational pairs in the same order.','original_theorems_imported':False},'scope':['NativeCompactInterpolation proves both inverse matrix equalities, coefficient recovery, injectivity, exact row response equivalence, and actual Ball membership of all ten probes.','NativeCompactKernelSpan proves a coefficient-matrix right inverse and explicit ten interior kernel rows for every coefficient vector.','Only numeric data and polynomial ordering were reused from original source; no Drk or Mathlib proof module is directly imported.','Strict source/compiler/direct-primary dependency pin checks are recorded; full import forest and all-owned axiom inventory are the separate package audit responsibility.','Constructed Gaussian-rational point and scalar carriers remain the scope; no completion or arbitrary full-datum carrier classification is asserted.'],'preserved_attempts':['NativeCompactInterpolation/0001: unavailable norm_num and opaque rational decide reduction','NativeCompactInterpolation/0002: scalar projection unfolding needed','NativeCompactInterpolation/0003: unused simp argument rejected by strict warnings','NativeCompactKernelSpan/0001: transpose order, notation annotation, and list membership simplification corrected']}
out=D/'interpolation-handoff.json';out.write_text(json.dumps(report,indent=2)+'\n');print(out);print(sha(out));print('pins',len(pins))

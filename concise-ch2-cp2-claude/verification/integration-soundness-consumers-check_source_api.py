from pathlib import Path
import json,re,hashlib
D=Path('/private/tmp/CH2SoundnessConsumers');T=Path('/private/tmp/CH2SoundnessConsumersReview')
plan=json.loads((T/'input-prepared-consumers.json').read_text())
sha=lambda s:hashlib.sha256(s.encode()).hexdigest()
def before(s,path):
 if path!='Concise/SolutionMembership.lean':return s.replace('ConstructiveCertifiedSoundness.legacy_checked_sound','checkTraceProofCode_sound_number')
 return s.replace('import Concise.ConstructiveCertifiedSoundness\n','').replace('numberFormula σ φ := ConstructiveCertifiedSoundness.encoded_sound q φ h.1 σ','numberFormula σ φ := checkTraceProofCode_sound_number q φ (proofMember_checked h) σ').replace('packet and reproduction condition. Numeric soundness uses the direct structural proof and formula encoding\ninverse. Compatibility and the full geometric reproduction semantics retain\ntheir separately audited foundations.','packet and reproduction condition. The semantic compatibility proofs retain\nthe inherited foundations; they are separate from the executable dependency\nreduction.')
def headers(s):
 out=[]
 for m in re.finditer(r'^(?:(?:private|protected|noncomputable)\s+)?(theorem|def|abbrev|lemma)\s+(\w+)',s,re.M):
  end=s.find(':=',m.end())
  if end>=0:out.append((m.group(1),m.group(2),s[m.start():end]))
 return out
rows=[]
for x in plan['files']:
 fresh=(D/x['path']).read_text();old=before(fresh,x['path'])
 assert sha(fresh)==x['prepared_sha256'];assert sha(old)==x['before_sha256']
 a,b=headers(old),headers(fresh);assert a==b,x['path']
 rows.append({'path':x['path'],'declaration_headers_compared':len(a),'exact_header_bytes_equal':True,'before_sha256':sha(old),'prepared_sha256':sha(fresh)})
(T/'public-source-api.json').write_text(json.dumps({'status':'passed','files':rows,'total_headers':sum(x['declaration_headers_compared'] for x in rows),'method':'Exact inverse of the independently reviewed twelve proof-body replacements recovers each pinned original SHA; all matched theorem/definition/abbreviation/lemma headers are byte-identical.'},indent=2)+'\n')
print('Public source headers preserved:',sum(x['declaration_headers_compared'] for x in rows))

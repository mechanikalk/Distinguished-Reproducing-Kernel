from pathlib import Path
import json,hashlib
D=Path(__file__).resolve().parent;R=D.parents[2];p=D/'manuscript-boundary.json';a=json.loads(p.read_text());saved=D/'manuscript-boundary-expanded.json';assert not saved.exists();saved.write_bytes(p.read_bytes())
sources={};refs={}
def short(x):
 if isinstance(x,dict):
  if {'path','line_start','line_end','source_sha256'}<=x.keys():
   path=x['path'];sid=next((k for k,v in sources.items() if v['path']==path),None)
   if sid is None:
    sid=f'S{len(sources)+1:02}';sources[sid]={k:x[k] for k in ['path','absolute_path','source_sha256']}
   rid=f"{sid}:{x['line_start']}-{x['line_end']}";refs[rid]={'source':sid,'line_start':x['line_start'],'line_end':x['line_end']};return rid
  return {k:short(v) for k,v in x.items()}
 if isinstance(x,list):return [short(v) for v in x]
 return x
# One source hash per file; exact line references remain explicit and reproducible.
selected={k:a[k] for k in ['status','scope','evidence_boundary','answer_for_proximity','two_distinct_manuscript_starting_points','minimal_primitive_checklist','additional_defining_structure_in_the_implemented_model','verified_current_results','precise_remaining_bridge','proposed_next_steps_not_verified_results','focused_ledger_rows','scope_limits']}
selected=short(selected)
selected['source_files']=sources;selected['line_references']=refs
selected['expanded_record_sha256']=hashlib.sha256(saved.read_bytes()).hexdigest()
p.write_text(json.dumps(selected,indent=2,ensure_ascii=False)+'\n');print(p,hashlib.sha256(p.read_bytes()).hexdigest(),p.stat().st_size)

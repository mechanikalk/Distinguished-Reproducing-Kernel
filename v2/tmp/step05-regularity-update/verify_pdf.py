from pathlib import Path
from pypdf import PdfReader
import datetime,hashlib,json,re
root=Path.cwd();here=root/'output/pdf/lean-review-guide';pdf=root/'output/pdf/drk-lean-step-by-step-review.pdf'
r=PdfReader(pdf);cards=json.loads((here/'review-index.json').read_text())
manifest=json.loads((here/'source-manifest.json').read_text());validation=json.loads((here/'proof-validation.json').read_text())
assert len(cards)==36
labels=[l['label'] for c in cards for l in c['logic_lines']]
texts=[p.extract_text() for p in r.pages]
assert labels==[x for t in texts for x in re.findall(r'^FOL[ \t]+(\d+\.\d+)[ \t]*$',t,re.M)]
assert len(labels)==130
assert manifest['proof_validation_reused'] and not validation['build_reused']
assert validation['refreshed_checks']==['checks/ClosureChecks.lean','checks/KernelGeometryBridgeChecks.lean','checks/SelectionChecks.lean']
assert validation['reused_check_count']==20
assert all(len(re.findall(r'^FOL[ \t]+(\d+\.\d+)[ \t]*$',t,re.M))==t.count('English.') for t in texts)
assert all(len(t)>650 for t in texts),[(i+1,len(t)) for i,t in enumerate(texts) if len(t)<=650]
assert 'DRAFT' not in ''.join(texts)
bookmarks={}
for i in range(1,37):
 p=r.get_destination_page_number(r.named_destinations[f'bookmark:{i}.1'])
 assert re.search(rf'STEP\s+{i:02d}\s*/\s*36',texts[p]),(i,p)
 bookmarks[str(i)]=p+1
links=0
for p in r.pages:
 for ref in p.get('/Annots',[]):
  a=ref.get_object().get('/A')
  if a and a.get('/S')=='/GoTo':
   d=a['/D']
   if isinstance(d,str):assert d in r.named_destinations
   else:assert r.get_page_number(d[0].get_object()) is not None
   links+=1
assert len(r.outline)==36
assert len(r.attachments)==6
for name in r.attachments:
 assert r.attachments[name]==[(here/name).read_bytes()],name
assert hashlib.sha256((root/validation['audit']['registry']).read_bytes()).hexdigest()==validation['audit']['registry_sha256']
assert manifest['source_hashes']==validation['source_hashes']
assert all(hashlib.sha256((root/p).read_bytes()).hexdigest()==h for p,h in manifest['source_hashes'].items())
assert validation['build']['passed'] and all(c['passed'] for c in validation['audit']['checks'])
for c in validation['audit']['checks']:assert c['sha256']==hashlib.sha256((root/c['path']).read_bytes()).hexdigest()
tex=(here/'review.tex').read_text()
assert not any(s in tex for s in ['K_0','k_z','k_w','s_n','F(s)','producedState'])
assert r'\operatorname{next}(A)' not in tex
assert r'A$ also denotes the admitted set' not in tex
assert r'\gamma(t)\in A' not in tex
log=(root/'tmp/pdfs/lean-review-guide/review.log').read_text()
assert not re.search(r'Overfull|Underfull|LaTeX Warning|Package .* Warning',log)
result={'verified_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'pages':len(r.pages),'steps':len(cards),'paired_logic_lines':len(labels),'module_count':manifest['implementation_modules'],'indexed_declarations':manifest['named_declarations_indexed'],'check_files_passed':validation['audit']['check_files'],'theorem_axiom_reports':validation['audit']['axiom_reports'],'source_hashes_match':True,'check_source_hashes_match':True,'consistent_kernel_and_state_notation':True,'each_formula_and_english_on_same_page':True,'toc_links_resolve':True,'internal_goto_links_checked':links,'step_start_pages':bookmarks,'latex_overflow_warnings':False,'pdf_sha256':hashlib.sha256(pdf.read_bytes()).hexdigest(),'visual_review':'Pending final rendered-page inspection.', 'proof_validation_reused':True, 'new_full_build':True, 'new_full_audit':False, 'targeted_checks_rerun':validation['refreshed_checks'], 'fresh_proof_validation_timestamp':validation['verified_at_utc'], 'revision':'Step 05 derives regularity from the verified actual return; two new theorems, no new data structures or datum assumptions'}
(here/'review-verification.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='step_start_pages'},indent=2))

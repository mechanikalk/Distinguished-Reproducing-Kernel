from pathlib import Path
from zipfile import ZipFile
from pypdf import PdfReader
import datetime,hashlib,json,re
root=Path.cwd();here=root/'output/pdf/lean-review-guide';pdf=root/'output/pdf/drk-lean-step-by-step-review.pdf'
r=PdfReader(pdf);cards=json.loads((here/'review-index.json').read_text())
m=json.loads((here/'source-manifest.json').read_text());v=json.loads((here/'proof-validation.json').read_text())
texts=[p.extract_text() for p in r.pages]
labels=[l['label'] for c in cards for l in c['logic_lines']]
assert len(cards)==37 and len(r.pages)==49 and len(labels)==137
assert labels==[x for t in texts for x in re.findall(r'^FOL[ \t]+(\d+\.\d+)[ \t]*$',t,re.M)]
assert all(len(re.findall(r'^FOL[ \t]+(\d+\.\d+)[ \t]*$',t,re.M))==t.count('English.') for t in texts)
assert all(len(t)>650 for t in texts)
assert '\ufffd' not in ''.join(texts)
bookmarks={}
for i in range(1,38):
 p=r.get_destination_page_number(r.named_destinations[f'bookmark:{i}.1'])
 assert re.search(rf'STEP\s+{i:02d}\s*/\s*37',texts[p]),(i,p)
 bookmarks[str(i)]=p+1
assert bookmarks['37']==45
links=0
for page in r.pages:
 for ref in page.get('/Annots',[]):
  a=ref.get_object().get('/A')
  if a and a.get('/S')=='/GoTo':
   d=a['/D']
   if isinstance(d,str):assert d in r.named_destinations
   else:assert r.get_page_number(d[0].get_object()) is not None
   links+=1
assert len(r.outline)==37 and len(r.attachments)==6
for name in r.attachments: assert r.attachments[name]==[(here/name).read_bytes()],name
assert m['source_hashes']==v['source_hashes']
for p,h in m['source_hashes'].items():assert hashlib.sha256((root/p).read_bytes()).hexdigest()==h,p
assert v['build']['passed'] and v['audit']['check_files']==24 and v['audit']['axiom_reports']==440
for c in v['audit']['checks']:
 assert c['passed'] and not c['reused']
 assert c['sha256']==hashlib.sha256((root/c['path']).read_bytes()).hexdigest()
with ZipFile(here/'lean-source-snapshot.zip') as z:
 for p,h in m['source_hashes'].items():assert hashlib.sha256(z.read(p)).hexdigest()==h,p
with ZipFile(root/'tmp/pdfs/kernel-measure-review/before.zip') as z:
 old=json.loads(z.read('output/pdf/lean-review-guide/review-index.json'))
 for previous,current in zip(old,cards):
  assert previous['step']==current['step']
  assert previous['fol']==current['fol']
  assert previous['logic_lines']==current['logic_lines']
tex=(here/'review.tex').read_text()
assert not any(s in tex for s in ['K_0','k_z','k_w','s_n','F(s)','producedState'])
assert r'\operatorname{next}(A)' not in tex
log=(root/'tmp/pdfs/lean-review-guide/review.log').read_text()
assert not re.search(r'Overfull|Underfull|LaTeX Warning|Package .* Warning',log)
result={'verified_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'pages':len(r.pages),'steps':len(cards),'paired_logic_lines':len(labels),
 'module_count':m['implementation_modules'],'indexed_declarations':m['named_declarations_indexed'],
 'check_files_passed':24,'theorem_axiom_reports':440,
 'source_hashes_match':True,'check_source_hashes_match':True,'embedded_source_hashes_match':True,
 'earlier_36_logic_and_english_pairs_unchanged':True,
 'consistent_kernel_and_state_notation':True,'each_formula_and_english_on_same_page':True,
 'toc_links_resolve':True,'internal_goto_links_checked':links,'step_start_pages':bookmarks,
 'latex_overflow_warnings':False,'pdf_sha256':hashlib.sha256(pdf.read_bytes()).hexdigest(),
 'visual_review':'Completed: all 49 pages inspected in six rendered contact sheets; pages 45-47 additionally inspected at full page size. No clipping, overlap, missing glyphs or broken formulas. New Step 37 spans pages 45-46; all seven formulas stay with their English readings.',
 'proof_validation_reused':True,'underlying_validation_all_checks_fresh':True,
 'new_lean_build_for_pdf':False,'new_lean_audit_for_pdf':False,
 'proof_validation_origin':v['validation_origin'],
 'proof_validation_timestamp':v['verified_at_utc'],
 'revision':'Step 37: exact kernel, whole-state metric and fixed measure preservation through the same actual recursion.'}
(here/'review-verification.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='step_start_pages'},indent=2))

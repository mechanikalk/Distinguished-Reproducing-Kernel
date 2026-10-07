from pathlib import Path
from zipfile import ZipFile
from pypdf import PdfReader
import datetime, hashlib, json, re

root=Path.cwd(); here=root/'output/pdf/lean-review-guide'
pdf=root/'output/pdf/drk-lean-step-by-step-review.pdf'
r=PdfReader(pdf); cards=json.loads((here/'review-index.json').read_text())
m=json.loads((here/'source-manifest.json').read_text())
v=json.loads((here/'proof-validation.json').read_text())
roles=json.loads((here/'lean-review-roles.json').read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
texts=[p.extract_text() for p in r.pages]
labels=[l['label'] for c in cards for l in c['logic_lines']]
assert len(cards)==37 and len(labels)==137
assert labels==[x for t in texts for x in re.findall(r'^FOL[ \t]+(\d+\.\d+)\b',t,re.M)]
assert all(len(re.findall(r'^FOL[ \t]+(\d+\.\d+)\b',t,re.M))==t.count('English.') for t in texts)
assert '\ufffd' not in ''.join(texts)
bookmarks={}
for i in range(1,38):
    p=r.get_destination_page_number(r.named_destinations[f'bookmark:{i}.1'])
    assert re.search(rf'STEP\s+{i:02d}\s*/\s*37',texts[p]),(i,p)
    bookmarks[str(i)]=p+1
    card=cards[i-1]; rule=roles['steps'][str(i)]
    assert card['review_role']==rule['role'] and card['review_role'] in texts[p]
    rowroles=rule.get('logic_roles',[rule['role']]*len(card['logic_lines']))
    assert [line['review_role'] for line in card['logic_lines']]==rowroles
    for line in card['logic_lines']:
        page=next(t for t in texts if re.search(r'^FOL[ \t]+'+re.escape(line['label'])+r'\b',t,re.M))
        # The label and role occupy the same display line in the typeset pair.
        assert re.search(r'^FOL[ \t]+'+re.escape(line['label'])+r'[ \t]+'+re.escape(line['review_role']),page,re.M),line['label']
links=0
for page in r.pages:
    for ref in page.get('/Annots',[]):
        a=ref.get_object().get('/A')
        if a and a.get('/S')=='/GoTo':
            d=a['/D']
            if isinstance(d,str):assert d in r.named_destinations
            else:assert r.get_page_number(d[0].get_object()) is not None
            links+=1
assert len(r.outline)==37 and len(r.attachments)==9
for name in r.attachments:assert r.attachments[name]==[(here/name).read_bytes()],name
assert m['source_hashes']==v['source_hashes']
for p,h in m['source_hashes'].items():assert sha(root/p)==h,p
assert m['role_index_sha256']==sha(root/'docs/lean-review-roles.json')
assert v['build']['passed'] and v['audit']['check_files']==24 and v['audit']['axiom_reports']==440
for c in v['audit']['checks']:
    assert c['passed'] and not c['reused']
    assert c['sha256']==sha(root/c['path'])
with ZipFile(here/'lean-source-snapshot.zip') as z:
    for p,h in m['source_hashes'].items():assert hashlib.sha256(z.read(p)).hexdigest()==h,p
with ZipFile(root/'tmp/optional-target-review/before.zip') as z:
    old=json.loads(z.read('output/pdf/lean-review-guide/review-index.json'))
    for previous,current in zip(old,cards):
        assert previous['step']==current['step']
        assert previous['fol']==current['fol']
        assert [{k:v for k,v in line.items() if k!='review_role'} for line in previous['logic_lines']]==[{k:v for k,v in line.items() if k!='review_role'} for line in current['logic_lines']]
    for path in m['source_hashes']:
        assert re.sub(r'^-- Review(?: role| setup):[^\n]*\n','',(root/path).read_text(),flags=re.M).encode()==re.sub(r'^-- Review(?: role| setup):[^\n]*\n','',z.read(path).decode(),flags=re.M).encode()
assert len(roles['declarations'])==581
for d in roles['declarations']:
    assert (root/d['path']).read_text().splitlines()[d['label_line']-1]==f"-- Review role: {d['role']} | {d['id']}"
tex=(here/'review.tex').read_text()
assert not any(s in tex for s in ['K_0','k_z','k_w','s_n','F(s)','producedState'])
assert r'\operatorname{next}(A)' not in tex
log=(root/'tmp/pdfs/lean-review-guide/review.log').read_text()
assert not re.search(r'Overfull|Underfull|LaTeX Warning|Package .* Warning',log)
result=dict(verified_at_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    pages=len(r.pages),steps=len(cards),paired_logic_lines=len(labels),
    module_count=m['implementation_modules'],indexed_declarations=m['named_declarations_indexed'],
    check_files_passed=24,theorem_axiom_reports=440,
    source_hashes_match=True,check_source_hashes_match=True,embedded_source_hashes_match=True,
    all_existing_fol_and_english_pairs_unchanged=True,lean_changes_only_role_comment_relabels=True,
    every_indexed_declaration_step_and_fol_line_labelled=True,role_counts=roles['counts'],
    each_formula_and_english_on_same_page=True,toc_links_resolve=True,
    internal_goto_links_checked=links,step_start_pages=bookmarks,attachments_checked=len(r.attachments),
    latex_overflow_warnings=False,pdf_sha256=sha(pdf),
    visual_review='Pending rendered-page inspection.',
    proof_validation_reused=False,underlying_validation_all_checks_fresh=True,
    proof_validation_origin=v['validation_origin'],proof_validation_timestamp=v['verified_at_utc'],
    revision='Optional target bookkeeping; retained response and orbit scope; direct dimension route and existing input suppliers.')
(root/'tmp/optional-target-review/structural-verification.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))

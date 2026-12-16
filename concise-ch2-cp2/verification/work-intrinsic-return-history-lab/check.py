"""Offline consistency checks for two separate replays and the pinned inputs."""
import json,hashlib,zipfile,argparse,re
from collections import Counter
from pathlib import Path
import replay,check_core

HERE=Path(__file__).resolve().parent
def read(f):return (HERE/f).read_text()
def sha(b):return hashlib.sha256(b).hexdigest()
def must(b,reason):
    if not b:raise ValueError(reason)

def check():
    txt=read('prior/targets.json')
    must(sha(txt.encode())=='0da97af08e03b477ccbfe19c5436e9e05173bcc33ca2bf2739134d8b06ba5516','Target hash')
    names=json.loads(txt)
    must(Counter(k for _,k in names.values())==
        Counter(open_filtered=153,open_repaired=9,open_search=2,open_types=8),'Historical classification')
    src,roots=check_core.assemble()
    a=json.loads(read('core-audit.json'))
    must(a['source']==sha(src.encode()) and a['roots']==roots,'Core replay input')
    must(len(set(a['names']))==len(a['names'])==194 and set(roots)<=set(a['names']),'Core scope')
    must(a['log'].splitlines()==
         ["'"+n+"' does not depend on any axioms" for n in roots]+
         ["Rejected corrupted proof "+n for n in roots]+
         ["Replayed 194 declarations including 47 theorems and generated 13 recursors."],'Core receipts')
    old,allroots,proofs=replay.source()
    doc=json.loads(read('legacy-audit.json'))
    must(doc['input_sha256']==sha(old.encode()),'Legacy replay input')
    must(doc['checked']==7614 and doc['trust']==doc['imports']==0 and not doc['newly_proved'],'Legacy settings')
    table={n:(k,m) for n,k,m in doc['table']}
    must(len(table)==len(doc['table'])==7399 and set(a['names'])<=set(table),'Historical input scope')
    must(sum(k=='theorem' for k,m in table.values())==4641,'Historical proof total')
    must(sum(k in {'opaque','quotient'} for k,m in table.values())==6,'Historical auxiliary constants')
    must(not any(k=='axiom' for k,m in table.values()),'Historical axiom')
    must(doc['boundaries']==len(names)==172 and set(table).isdisjoint(names),'Excluded old proofs')
    bounds=dict(re.findall(r'\(\x60([\w.]+), \x60([\w.]+)\)',next(
        line for line in old.splitlines() if 'let boundaries : List' in line)))
    must(bounds=={n:v[0] for n,v in names.items()},'Historical source signatures')
    must(set(bounds.values())<=set(table),'Checked propositions')
    must([n for n,k,t,ax in doc['roots'] if t and not ax]==allroots,'All roots have empty axiom lists')
    must([n for n,k,t,ax in doc['roots'] if k=='theorem']==proofs,'Historical theorem roots')
    must([n for n,c in doc['scopes']]==proofs,'Scope coverage')
    for n,closure in doc['scopes']:
        must(n in closure and set(closure)<=set(table),'Dependency coverage '+n)
        if n.endswith('finiteCalibration'):continue
        for q in closure:
            k,m=table[q]
            must(k not in ('opaque','quotient') and (m=='Local' or m.startswith('Init.')),
                'Unexpected dependency of '+n+' on '+q)
    logs=read('legacy-replay.log').splitlines()
    must(logs==['Corrupted proof rejected '+n for n in proofs]+[
      'Verified 4641 verified-bit memberships each on the constructed table, on the countable complex model and universally under WholeComparison',
      'Verified 4641 first-step and all radial fixed-state memberships each on the constructed table, on the countable complex model and universally under WholeComparison',
      'Verified 4641 finite-depth memberships each universally under WholeComparison'],'Membership and control receipts')
    print('Checked 24 standalone theorem roots and 27 historical comparison roots. The 172 historical signatures remain conditional.')

FILES=['README.md','ReturnFiniteRules.lean','Boundary.lean','check_core.py','replay.py','check.py',
    'prior/reduction-input.txt','prior/legacy-input.txt','prior/targets.json',
    'core-audit.json','legacy-audit.json','legacy-replay.log']

def manifest():return ''.join(sha((HERE/f).read_bytes())+'  '+f+'\n' for f in FILES)
def pack():
    (HERE/'SHA256SUMS').write_text(manifest())
    with zipfile.ZipFile(HERE/'FiniteRules.zip','w') as z:
        for f in FILES+['SHA256SUMS']:
            info=zipfile.ZipInfo(HERE.name+'/'+f,(2026,12,15,0,0,0))
            z.writestr(info,(HERE/f).read_bytes(),compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--pack',action='store_true')
    args=ap.parse_args()
    check()
    if args.pack:pack()
    must(manifest()==read('SHA256SUMS'),'Manifest')


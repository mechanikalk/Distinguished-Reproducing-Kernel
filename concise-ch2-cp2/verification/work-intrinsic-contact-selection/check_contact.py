"""Check the recorded results offline. Run replay_contact.py separately for a new kernel replay."""
from contact_inventory import ROOT, sha, baseline, markdown
import json
import re
import zipfile
import sys
from collections import Counter

def check(ok,why):
    if not ok:
        raise ValueError(why)

def read(p):
    return json.loads((ROOT/p).read_text())

a=read('contact-audit.json')
c=read('contact-closure.json')
terms=set(a['terms'])
rows={r['name']:r for r in a['rows']}
owners=set(a['owners'])
proofs=a['proofs']
previous,_=baseline()
with zipfile.ZipFile(ROOT/'JointAdjoints.zip') as base:
    prefix='work-intrinsic-joint-adjoints/'
    old=[f for f in base.namelist() if f.endswith('.lean')]
    check(len(old)==406 and all(base.read(f)==(ROOT/f[len(prefix):]).read_bytes() for f in old),'copied sources')
    imports=json.loads(base.read(prefix+'joint-imports.json'))
    check(not imports['mathlib'] and not any(n.startswith('Mathlib') for n in imports['modules']),
          'upstream imports')
    check(imports['root_imports']==['import TurnAdjoint','import GrowthModel','import Lean'],'roots')
log=(ROOT/'contact-replay.log').read_text().splitlines()
for p,h in a['sources'].items():
    check(sha((ROOT/p).read_bytes())==h,p)
check(c['audit_sha256']==sha((ROOT/'contact-audit.json').read_bytes()),'audit digest')
check(c['replay_input']==a['replay_input'] and log[0]=='Combined input '+a['replay_input'],'input')
check(a['trust']==a['imports']==0 and a['control_rejected'] and 'Corrupted proof rejected' in log,'control')
check(not owners.intersection(a['excluded']),'exclusions')
check(not terms.intersection({'propext','Quot.sound','Classical.choice','sorryAx'}),'axioms')
check(not any(n.startswith(('Mathlib','Drk')) for n in terms|owners),'forbidden dependency')
check(len(a['memberships'])==3 and all(s.startswith('Verified '+str(proofs)+' ') and s in log
      for s in a['memberships']) and all(any(t in s for s in a['memberships'])
      for t in ('finite-depth','first-step','verified-bit')),'recordings')
check(len(terms)==len(a['terms'])==c['submitted'] and terms==c['terms'].keys(),'terms')
check(len(terms)+a['generated']==a['checked'],'generated recursors')
check(len(previous)==a['prior_terms']==15610 and previous.keys()<=terms,'baseline coverage')
check(all(c['terms'][n]==v for n,v in previous.items()),'baseline types')
check(Counter(v[1] for v in c['terms'].values())==c['kinds'] and c['kinds']['theorem']==proofs,'kinds')
check(len(rows)==len(a['rows'])==a['declarations']==59 and a['theorems']==56,'inventory')
check(set(rows)=={t['root'] for t in a['traces']} and set(rows)<=terms,'dependencies')
check(len({r['module'] for r in rows.values()})==13,'module count')
check(sum(r['kind']=='theorem' for r in rows.values())==a['theorems'],'proof count')
check(set(rows)==set(a['declared_roots']),'exact local roots')
check(not set(imports['modules']).intersection({r['module'] for r in rows.values()}),'ownership')
module_check=read('contact-modules.json')
check(set(module_check)=={t['module'] for t in rows.values()},'independent module set')
for m,data in module_check.items():
    check(data['sha256']==a['sources'][m+'.lean'] and
          data['names']==sorted(n for n,t in rows.items() if t['module']==m),'independent build '+m)
for n,row in rows.items():
    check(not row['axioms'] and [row[k] for k in c['columns']]==c['terms'][n],n)
    check(n.split('.Joint.')[-1].split('.')[0] in re.findall(r'^(?:theorem|def) (\w+)',(ROOT/(row['module']+'.lean')).read_text(),re.M),n)
check((ROOT/'contact-propositions.md').read_text()==markdown(a,c),'proposition index')
check({n for n in a['sources'] if n.endswith('.lean')}=={str(p.relative_to(ROOT)) for p in ROOT.rglob('*.lean')},'Lean files')
files=sorted(set(a['sources'])|{'check_contact.py','verify_modules.py','contact-modules.json','contact_inventory.py','contact-audit.json',
    'contact-replay.log','contact-closure.json','contact-propositions.md','CONTACT.md','lean.sh','lean_path.txt'})
print(f"{len(rows)} new declarations. Verified the saved inventory for {proofs} proofs and {len(terms)} terms.")
if '--pack' in sys.argv:
    dest=ROOT/'ContactSelection.zip'
    folder='work-intrinsic-contact-selection/'
    with zipfile.ZipFile(dest,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=7) as z:
        for f in files:
            z.write(ROOT/f,folder+f)
    with zipfile.ZipFile(dest) as z:
        check(z.namelist()==[folder+f for f in files],'paths')
        for f in files:
            check(z.read(folder+f)==(ROOT/f).read_bytes(),f)
    print(f"Verified {len(files)} files in {dest.name}. SHA256 {sha(dest.read_bytes())}")

"""Verify published hashes, coverage and offline index consistency.
The two source replay scripts perform the independent Lean kernel checks.
"""
import json, hashlib, re, sys
from pathlib import Path
import joint_inputs
base=Path(__file__).resolve().parent

def sha(f):
    return hashlib.sha256((base/f).read_bytes()).hexdigest()

def get(f):
    return json.loads((base/f).read_text())

def check(b, why):
    if not b: raise ValueError(why)

a,b=get('joint-audit.json'),get('fold/audit.json')
imports,closure,index=map(get,('joint-imports.json','joint-closure.json','joint-basis.json'))
for r,n,m in ((a,1426,404),(b,18,2)):
    for f,h in r['sources'].items():
        check(sha(f)==h,f)
    terms=set(r['terms'])
    owners=set(r['owners'])
    local={row['name'] for row in r['rows']}
    check(len(terms)+r['generated']==r['checked'] and r['control_rejected'],'kernel controls')
    check(r['trust']==r['imports']==0,'trust or imports')
    check(not terms.intersection({'sorryAx','propext','Classical.choice','Quot.sound'}),'axiom name')
    check(not any(k.startswith(('Mathlib','Drk')) for k in terms|owners),'module exclusion')
    check(not owners.intersection(r['excluded']),'exclusion list')
    check(len(r['memberships'])==2 and all(s.startswith("Verified "+str(r['proofs'])+" ") for s in r['memberships']),'recordings')
    check(len(local)==r['declarations']==len(r['rows']) and local<=terms,'root coverage')
    check({x['root'] for x in r['traces']}==local,'dependency rows')
    check(r['theorems']==n==sum(t['is_theorem'] for t in r['rows']),'proof count')
    check(not any(t['axioms'] for t in r['rows']),'axiom audit')
    check(len(set(t['module'] for t in r['rows']))==m,'module coverage')
sources={f for f in b['sources'] if f.endswith('.lean')}
check(len(sources)==imports['local_files']==406,'local sources')
check(imports['runner_sha256']==sha('run_joint.py') and imports['supplement_sha256']==sha('fold/replay.py'),'runners')
check(not imports['mathlib'] and len(set(imports['modules']))==imports['module_count'],'import check')
check(not any(m.startswith('Mathlib') for m in imports['modules']),'Mathlib import')
check(index['replay_input']==closure['replay_input']==a['replay_input'],'primary input')
check(index['supplement_input']==b['replay_input'],'supplement input')
check(sha('joint-closure.json')==index['closure_sha256'],'closure hash')
check(set(closure['terms'])==set(a['terms']),'primary terms')
extra={row['name'] for row in b['rows']}
check(extra==set(b['terms'])-set(a['terms']),'supplement overlap')
allterms=dict(closure['terms'])
for t in b['rows']:
    allterms[t['name']]=[t['module'],t['kind'],t['type']]
proofs={n for n,(_,kind,_) in allterms.items() if kind=='theorem'}
check(len(proofs)==a['proofs']+18 and len(proofs.intersection(b['terms']))==b['proofs'],'proof overlap')
check(proofs=={n for n,t in index['entries'].items() if t['replay_module']},'basis coverage')
for n in proofs:
    row=index['entries'][n]
    check(not row['axioms'] and row['statement']==allterms[n][2],n)
check(sum(bool(row['axioms']) for row in index['entries'].values())==2718,'earlier dependencies')
formulas=get('joint-inputs.json')
joint_inputs.validate(formulas)
check(joint_inputs.render(formulas)==(base/'INPUTS.md').read_text(),'input guide')
lines=['# Orthogonality and recording proofs','',
       'The [supplement](fold/audit.json) checks 18 additional theorems and one definition. '
       'It shares all other dependencies with the [primary replay](joint-audit.json). '
       'Every axiom list is empty. The displayed types retain their hypotheses.','']
for m in ('JointOrthogonal','JointFold'):
    f='fold/'+m+'.lean'
    src=(base/f).read_text()
    decls=re.findall(r'^(?:theorem|def) (\w+)',src,re.M)
    check(decls==re.findall(r'^#print axioms (\w+)',src,re.M),f)
    check(not re.search(r'\b(axiom|admit|sorry|unsafe|partial)\b',src),f)
    lines+=['## '+m,'']
    for k in decls:
        t,=[t for t in b['rows'] if t['module']==m and t['name'].endswith('.'+k)]
        ln=1+src[:re.search(r'^(?:def|theorem) '+k+r'\b',src,re.M).start()].count('\n')
        size,=[tr['size'] for tr in b['traces'] if tr['root']==t['name']]
        lines+=[f'### [{k}]({f}#L{ln})','',f"Lean {t['kind']} · {size:,} declarations in closure.",
                '','```lean',t['type'],'```','']
path=base/'SUPPLEMENT.md'
out='\n'.join(lines)
if '--save' in sys.argv: path.write_text(out)
check(path.read_text()==out,'supplement guide')
print('Checked',len(sources),'Lean sources,',len(allterms),'distinct submitted declarations,',len(proofs),'proofs.')
print('Replayed theorem roots by source',a['theorems'],b['theorems'],'including',len(a['generated_proofs']),'generated.')
print('These checks validate saved reports. Run both Lean replays to recheck proof terms.')

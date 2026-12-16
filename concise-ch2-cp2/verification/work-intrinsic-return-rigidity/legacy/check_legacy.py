"""Offline checks for the cross-dependencies among 13 historical statements."""
from collections import Counter
from replay_legacy import HERE, PIN, NS, assemble, json, require, sha

def check():
    src, names, targets=assemble()
    d=json.loads((HERE/'legacy-audit.json').read_bytes())
    require(d['archive']==PIN and d['input_sha256']==sha(src.encode()) and
            (HERE/'legacy-input.txt').read_text()==src,'submitted input')
    require(d['targets']==targets and d['newly_proved']==[] and
            Counter(k for n,k in targets.values())==Counter(open_types=8,open_filtered=3,open_search=2)
            and d['boundaries']==13,'credit and type comparisons')
    require(d['imports']==d['trust']==0 and d['checked']==7080,'kernel replay')
    table={n:(k,m) for n,k,m in d['table']}
    count=Counter(k for k,_ in table.values())
    require(len(table)==len(d['table']) and count==Counter(theorem=4452,definition=1817,
            constructor=302,inductive=250,recursor=44,quotient=4,opaque=2),'kernel declarations')
    blocked={'Classical.choice','propext','Quot.sound','sorryAx'}|set(targets)
    require(not blocked.intersection(table) and all(n in table for n,_ in targets.values()),
            'excluded inputs or missing definitions')
    require([n for n,k,t,a in d['roots'] if not a and t and table[n][0]==k]==names
            and len(names)==len(d['roots'])==15,'root inventory')
    rules={m for m,k in targets.values() if k=='open_filtered'}
    func={'Concise.Front.functionRule'}
    pair=rules-func
    expected={'search':(919,pair),'reflect':(487,pair),'geometry':(1804,pair),
              'update':(1702,func),'reduction':(2198,rules)}
    require(len(d['scopes'])==len(expected) and
            {n for n,_ in d['scopes']}=={NS+n for n in expected},'scope names')
    for n,items in d['scopes']:
        deps=set(items)
        size,used=expected[n.removeprefix(NS)]
        require(n in deps and len(items)==len(deps)==size and deps<=set(table) and
                deps & rules==used and 'Concise.Front.numeralRule' not in deps and
                not any(m.startswith('Concise.FieldModel.') for m in deps),n)
        if n==NS+'search':
            require(not any(table[m][0]=='quotient' for m in deps),'search quotient')
    log=(HERE/'legacy-replay.log').read_text().splitlines()
    corrupt=['Corrupted proof rejected '+n for n in names if table[n][0]=='theorem']
    require(len(corrupt)==10 and log[:10]==corrupt and len(log)==13,'corrupted controls')
    for i,law in enumerate(('verified-bit','first-step and all radial fixed-state','finite-depth')):
        require(log[10+i].startswith('Verified 4452 '+law+' memberships each ') and
                log[10+i].endswith('universally under WholeComparison'),'recording')
    print('Verified 13 exact historical comparisons and 10 conditional consequences of three historical rules.')
    print('No unconditional credit. Checked 7,080 declarations, including 4,452 proofs, at zero trust with zero imports.')

if __name__=='__main__':
    check()

"""Check the exact declarations and archived zero-trust replay without loading Lean."""
from collections import Counter
from replay_legacy import HERE,PIN,assemble,json,require,sha

def main():
    src,names,targets=assemble()
    d=json.loads((HERE/'legacy-audit.json').read_bytes())
    require(d['archive']==PIN and d['input_sha256']==sha(src.encode()) and
            (HERE/'legacy-input.txt').read_text()==src,'combined input')
    require(d['targets']==targets and d['newly_proved']==[] and
            Counter(k for _,k in targets.values())==Counter(open_types=8,open_filtered=153,open_search=2)
            and d['boundaries']==163,'type comparison')
    table={n:(k,m) for n,k,m in d['table']}
    count=Counter(k for k,_ in table.values())
    require(len(table)==len(d['table']) and not set(count)-set(
        'theorem definition constructor inductive recursor quotient opaque'.split()),'allowed declarations')
    require(d['imports']==d['trust']==0 and d['checked']==7421 and len(table)==7206 and count['theorem']==4532, 'kernel')
    blocked={'Classical.choice','propext','Quot.sound','sorryAx'}|set(targets)
    require(not blocked.intersection(table) and all(n in table for n,_ in targets.values()),'support')
    require([n for n,k,t,a in d['roots'] if not a and t and table[n][0]==k]==names
            and len(names)==len(d['roots'])==35 and sum(table[n][0]=='theorem' for n in names)==24,'root inventory')
    ns='Concise.Front.Filter.'
    picked={ns+f't{i:03d}' for i in (1,31,32,33,34,35,36,37,39,40,42,43,45,46,47,48,50,54,70,79,87,88,89,111)}
    helpers={m for m,k in targets.values() if k=='open_filtered'}
    require(len(helpers)==153 and len(picked)==24 and picked <= helpers,'rule ledger')
    import re
    def conjuncts(tag):
        part=src.split('def '+tag+' : Prop :=' ,1)[1].split('\n\n',1)[0]
        return {ns+n for n in re.findall(r'\bt[0-9]{3}\b',part)}
    require(conjuncts('selected')==picked and conjuncts('filtered')==helpers and
            len(conjuncts('arithmetic'))==119,'generated conjunctions')

    reduced=picked-{ns+f't{i:03d}' for i in (35,70,111)}
    require(conjuncts('smaller')==reduced and len(reduced)==21,'reduced helpers')
    require('t089 ∧ eliminate' in src and
            'def eliminate : Prop := ∀ P : Prop, ¬¬P → P' in src and
            'def identify : Prop := ∀ {P Q : Prop}, (P ↔ Q) → P = Q' in src,'logical principles')
    six={ns+f't{i:03d}' for i in (1,34,36,45,47,48)}
    require(conjuncts('six')==six and 't048.{0} ∧ eliminate' in src,'six hypotheses')
    base=six|{ns+f't{i:03d}' for i in (40,42,46,50,54)}
    require(conjuncts('baseRules')|six==base and len(base)==11 and len(reduced-base)==10, 'eleven helpers')
    require(reduced-base=={ns+f't{i:03d}' for i in (31,32,33,37,39,43,79,87,88,89)},'ten reduced')
    size={'diagonalExact': 2512, 'underCommon': 2523, 'commonDiagonals': 369, 'fixedEquality': 200, 'equalityPresentation': 221, 'treesExact': 387, 'nilExact': 341, 'natExact': 416, 'zeroExact': 216, 'natOr': 82, 'listTag': 216}
    require(len(d['scopes'])==len(size) and {n for n,_ in d['scopes']}==
            {ns+n for n in size},'scopes')
    for n,items in d['scopes']:
        deps=set(items)
        key=n.removeprefix(ns)
        require(n in deps and len(items)==len(deps)==size[key] and deps<=set(table),'closure')
        if key in ('diagonalExact','underCommon'):
            require(deps.issuperset(m for m,k in targets.values()),'joint closure')
        else:
            require(not any(table[m][0] in ('quotient','opaque') for m in deps),'subproof boundary')
        if key=='diagonalExact':
            require(ns+'baseRules' in deps and ns+'diagonals' in deps and ns+'commonValue' not in deps,
                    'common value unused in exact criterion')
            require(all(ns+r in deps for r in ['nilExact','zeroExact','treesExact','natExact','logical']),
                    'all reductions')
        if key=='underCommon':
            require(ns+'commonDiagonals' in deps and ns+'diagonalExact' in deps,'uniform derivation')
        if key in ('commonDiagonals','fixedEquality','equalityPresentation'):
            require(deps&helpers==six and ns+'commonValue' in deps, 'uniformity test')
        if key!='equalityPresentation':
            require(ns+'identify' not in deps,'extra hypothesis')
        if key=='natOr':
            require(not deps&helpers and ns+'eliminate' not in deps,'local zero construction')
        if key=='listTag':
            require(deps&helpers==base and ns+'natOr' in deps,'list induction')
        if key in ('zeroExact','natExact','treesExact','nilExact'):
            expect={'zeroExact':(79,), 'natExact':(39,43), 'treesExact':(31,32,33,87,88,89),
                    'nilExact':(37,)}[key]
            original=six if key in ('treesExact','nilExact') else base
            require(deps&helpers==original|{ns+f't{i:03d}' for i in expect},key+' helper dependency')
    log=(HERE/'legacy-replay.log').read_text().splitlines()
    corrupt=['Corrupted proof rejected '+n for n in names if table[n][0]=='theorem']
    require(log[:-3]==corrupt,'corrupted controls')
    for i,law in enumerate(('verified-bit','first-step and all radial fixed-state','finite-depth')):
        require(log[-3+i].startswith('Verified '+str(count['theorem'])+' '+law+' memberships each ') and
                log[-3+i].endswith('universally under WholeComparison'),'recording')
    print('Checked 163 historical type comparisons and the equivalent eleven helpers, double negation elimination and diagonal laws. Zero new unconditional credits.')
    print('Checked',d['checked'],'declarations with',count['theorem'],'submitted proofs.')
if __name__=='__main__':
    main()

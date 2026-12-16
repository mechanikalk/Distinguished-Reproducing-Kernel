"""Offline verification of the support repairs and their precise historical scope."""
from replay_scalars import *

PINS = {
    "scalars-audit.json": "5c4ad061dbd215e05b40ce14d0197ca190dc97fcc409cd6c9566379dee08c5a2",
    "scalars-index.md": "0f6128200b44dbb281421b1a4e213b698778c3ef75d011911751fd4c88575fb6",
    "scalars-input.txt": "f6f13e7116fae03298db053ce52c3be47387af02a0f78589c67ca9719b706b87",
    "scalars-replay.log": "a281658b62c0ce599171d78d65ebb3e3c8b9542d07f8d41a340cfeeccc5c82dc"
}
SIZES = {"helper": 253, "supported": 469, "roots": 573, "fixes": 243, "table": 7760, "kernel": 7991, "theorems": 5042}
GROUPS = {'proved':63, 'residual':8, 'matrix':2, 'multiset':16, 'both':282, 'binary':8, 'unary':7}

RETAINED=('unaryCompatibility','orderTarget','memLaw','nodupLaw')
DEDUCED=('binaryCompatibility','forgetInverse','zeroLeftLaw','zeroRightLaw','scalarOneLaw',
         'addAssocLaw','commuteLaw','negativeLaw','actionLaw','mapAction','mapIdentity','arrowLeft',
         'arrowRight','arrowSum','consLaw','mapLaw','eraseLaw','unionLaw','chartConclusion')

def index(s,d,p):
    new=set(s['groups']['proved'])
    rows=['# Arithmetic support and remaining types','',
        'The [kernel report](scalars-audit.json) records each root type, level-sensitive replacement '
        'checks, declarations and residual proof dependencies. The arithmetic lemmas and support '
        'repairs carry no credit toward the count of 63 recovered historical theorems.','']
    names={m.removeprefix(NS):n for n,m in s['boundaries'].items()}
    rows+=['## The 23 supporting statements with clear types','',
           'The [two-premise theorem](Four.lean#L28) derives the 19 listed consequences and all '
           'eight arithmetic statements. The [joint equivalence](Four.lean#L38) retains two '
           'further multiset equalities. All four retained premises remain open.','',
           '| Role | Original name | Checked proposition |','|---|---|---|']
    for role,group in [('Premise',RETAINED[:2]),('Also open',RETAINED[2:]),('Consequence',DEDUCED)]:
        for m in group:
            rows.append('| '+role+' | '+chr(96)+names[m]+chr(96)+' | '+chr(96)+m+chr(96)+' |')
    rows+=['']
    for title,ns in [('Previously proved original statements',sorted(new)),
                     ('Newly discharged support',sorted(set(s['helper'])-set(p['numbers']['selection']['helper']))),
                     ('Previously unresolved common rational obligations',p['previous']['common_remaining']),
                     ('Other shared obligations',sorted(set(s['common'])-set(p['previous']['common_remaining']))),
                     ('Further checked obligations',sorted(set(p['numbers']['selection']['helper'])-set(s['common']))),
                     ('Further checked declarations',sorted(set(s['supported'])-set(s['helper'])-new))]:
        rows+=['## '+title,'','| Historical declaration | Kind | Checked body |','|---|---|---|']
        for n in ns:
            fix=s['fixes'].get(n)
            kind='theorem' if n in new else d[n][0]
            rows.append('| '+chr(96)+n+chr(96)+' | '+kind+' | '+
                (chr(96)+fix+chr(96) if fix else 'Original')+' |')
        rows+=['']
    rows+=['## Propositions used in the conditional reductions', '',
        'These expressions are checked against the original types. Their historical proofs '
        'are absent from the replay.', '']
    for n,m in s['boundaries'].items():
        rows+=['- '+chr(96)+m.removeprefix(NS)+chr(96)+' records '+chr(96)+n+chr(96)]
    rows+=['']
    for k,t in [('residual','Statements with cleared type dependencies and open proofs'),
                ('matrix','Matrix statements requiring the generic equivalence projection proof'),
                ('multiset','Finite set and multiset dependencies'),
                ('unary','Unary quotient compatibility'),
                ('binary','Binary quotient compatibility'),
                ('both','Both quotient compatibility statements')]:
        ns=s['groups'][k]
        rows+=['## '+t+' ('+str(len(ns))+')','']
        rows+=['- '+chr(96)+n+chr(96) for n in ns]
        rows+=['']
    return '\n'.join(rows)+'\n'

def check():
    for f,h in PINS.items(): require(sha((HERE/f).read_bytes())==h,'changed file '+f)
    p=baseline()
    d,r=graph(p)
    s=plan(p,d,r)
    text=source(p,s)
    s.pop('body')
    a=json.loads((HERE/'scalars-audit.json').read_bytes())
    require(a['archive']==PIN and a['sources']=={f:sha((HERE/f).read_bytes())
            for f in (*FILES,'archive.py','replay_scalars.py')},'source checksums')
    old=p['previous']
    new=set(s['groups']['proved'])
    require(a['selection']==s and a['newly_proved']==[] and new==set(p['parent']['newly_proved']) and
        {k:len(v) for k,v in s['groups'].items()}==GROUPS and
        sorted(n for ns in s['groups'].values() for n in ns)==sorted(p['reach']['frontier']) and
        len(s['blocked'])==386 and new==set(s['fixes'])&set(s['blocked']),'historical partition')
    require(all(p['observed']['classes'][n]=='open_types' and p['rows'][n]['axioms']
                for n in new),'prior status')
    last=p['numbers']['selection']
    require(set(last['fixes'].items())<=set(s['fixes'].items()) and
        set(last['helper']) < set(s['helper']) and set(last['roots']) < set(s['roots']) and
        set(PARENT)==set(p['scripts']) and last['groups']==s['groups'],'parent extension')
    require(len(s['common'])==113 and not s['common_remaining'] and len(old['common_remaining'])==33
        and set(old['common_remaining'])<=set(s['common']) and set(old['helper'])<=set(s['helper'])
        and len(set.union(*(set(xs) for xs in p['reach']['frontier_proofs'].values())))==470
        and set(old['fixes'].items())<=set(s['fixes'].items()),'support progression')
    require((HERE/'scalars-input.txt').read_text()==text and sha(text.encode())==a['input_sha256'],'combined input')
    require((HERE/'scalars-index.md').read_text()==index(s,d,p),'index')
    table={n:(k,m) for n,k,m in a['table']}
    roots={n:(k,t,axes) for n,k,t,axes in a['roots']}
    count=sum(k=='theorem' for k,m in table.values())
    sizes={k:len(s[k]) for k in ('helper','supported','roots','fixes')}
    sizes.update(table=len(table),kernel=a['checked'],theorems=count)
    require(sizes==SIZES and a['imports']==a['trust']==0 and a['control_rejected'] and
            len(table)==len(a['table']),'kernel configuration')
    require(set(roots)==set(s['roots'])|set(s['supported']) and len(roots)==len(a['roots']) and
        all(not ax and table[n][0]==k and t.strip() for n,(k,t,ax) in roots.items()),'root types')
    require(all(roots[n][:2]==roots[m][:2] and roots[n][0]=='theorem'
                for n,m in s['fixes'].items()),'proof replacements')
    require(all(d[n][0]==roots[n][0] for n in set(s['supported'])-new),'historical kinds')
    require(set(s['blocked'])&set(table)==new and not set(table)&set(AX) and 'sorryAx' not in table
        and all(k in ('theorem','definition','constructor','inductive','opaque','recursor','quotient')
            for k,m in table.values()),'historical names and axiom exclusions')
    require({n for n in table if p['observed']['classes'].get(n,'').startswith('open_')}==new,'unresolved name')
    require(not {n for n in table if p['ledger']['classes'].get(n,'').startswith('open_')},
            'unresolved historical theorem')
    require({n for n,(k,m) in table.items() if k=='quotient'}==set(QUOT) and
            {'Rat.linearOrder','Rat.instField','Rat.instIsStrictOrderedRing','Real','Complex'}<=set(table),
            'primitive and arithmetic dependencies')
    require(all(NS+n in roots for n in ('tripleStable','eightOfThree','threeEnough','ruleSequence','sectionLeft','sectionRight','scalarSection','projectionSection','projectionFull',
            'oneTestEight','oneTestAll','testClass','equalityReadback','reciprocalCauchy',
            'directComplex','discriminate','readbackResidual','eightSufficient','graphExt',
            'firstPieces','belowRadicand','dropTag','decAProof8','inferTrace8',
            'residualReduction','binaryBoundary','unaryBoundary',
            'inverseBoundary','binaryResidual','binaryInversion','inverse','power','transitive','antisymm')),'boundary proofs')
    boundaries=s['boundaries']
    require(all(NS+n in roots for n in ('orderReads','orderEight','zeroOrderTests','squareDetects',
        'cauchyStable','identifyEveryClass','reducedRules','threeInstances','sectionsFromBinary',
        'linearConsequence','sectionPackageExact','permutationRules','twoRules','fourRules','allFiniteIndices',
        'noRepeatedIndices','linearComposeAdd','inverseMapScale','cancelUnit','integerUnitReverse',
        'unionFirst','unionSecond','erasingPerm','bitwiseDecrease')), 'new checked reductions')
    require(len(boundaries)==a['boundaries']==33 and set(boundaries.values())<=set(roots)
        and not set(boundaries)&set(table) and set(s['groups']['residual'])<=set(boundaries)
        and len([n for n in boundaries if p['ledger']['classes'].get(n,'').startswith('open_')])==11,
        'conditional targets')
    dirty=set().union(*(set(xs) for xs in backpaths(d,set(s['fixes']),AX).values()))
    require({n for n,ds in r.items() if not set(ds)&dirty}==new|set(s['groups']['residual']),
            'all prior open types checked')
    pending=set.union(*(set(xs) for xs in p['reach']['frontier_proofs'].values()))-set(s['helper'])
    clear={n for n in pending if not any(t and x in dirty for x,t in d[n][1].items())}
    require(len(clear)==23 and clear==set(boundaries)&pending and len(s['helper'])==253 and
        len(last['helper'])==215 and p['numbers']['newly_proved']==[], 'support types')
    require({boundaries[n].removeprefix(NS) for n in clear}==set(RETAINED+DEDUCED)
        and len(DEDUCED)==19 and len(RETAINED)==4 and len(clear & set(s['groups']['residual']))==1
        and len(set(s['fixes'])-set(last['fixes']))==32,'joint reduction inventory')
    lines=(HERE/'scalars-replay.log').read_text().splitlines()
    require(lines==['Corrupted equivalence rejected']+a['memberships'] and len(lines)==4 and
        all(any(l.startswith(f'Verified {count} {tag} memberships each') and 'universally under WholeComparison' in l
        for l in a['memberships']) for tag in ('verified-bit','first-step and all radial fixed-state','finite-depth')),
        'membership checks')
    print('Verified all 113 common Cauchy support obligations and',len(s['helper']),'of 470 total.')
    print('Verified',len(s['helper'])-len(last['helper']),'additional supporting statements.')
    print('Verified 33 conditional targets at their original types and universe parameters.')
    print('No new historical credit. 63 original proofs retained, 323 outstanding targets.')
    print('Saved replay verified for',count,'proofs with zero imports, zero trust and no axiom declarations.')

if __name__=='__main__':
    check()

"""Offline verification of the support repairs and their precise historical scope."""
from replay_exact import *

PINS = {
    "exact-audit.json": "cb85f155f7bb0fa39949af1071261f91c577f8f0f094b50000302b2eab083903",
    "exact-index.md": "d1b5ef293ae7c938174e0e62f9306e8f64183017dcd797a8eabb19f45319c210",
    "exact-input.txt": "01e965c56def27d6ea4a24d82a97d2dbc0e1dd619c992d51ad3657f483002104",
    "exact-replay.log": "a6533fbd8f8c0f06985801c3240deb9f46725ef0576369f28c26ebfa1842dce9"
}
SIZES = {"helper": 253, "supported": 520, "roots": 713, "fixes": 291, "table": 8423, "kernel": 8663, "theorems": 5377}
GROUPS = {'proved':63, 'residual':8, 'matrix':2, 'multiset':16, 'both':282, 'binary':8, 'unary':7}

RETAINED=('unaryCompatibility','orderTarget','memLaw','nodupLaw')
DEDUCED=('binaryCompatibility','forgetInverse','zeroLeftLaw','zeroRightLaw','scalarOneLaw',
         'addAssocLaw','commuteLaw','negativeLaw','actionLaw','mapAction','mapIdentity','arrowLeft',
         'arrowRight','arrowSum','consLaw','mapLaw','eraseLaw','unionLaw','chartConclusion')

def expected_refs(n):
    if n=='Concise.AffineStabilizerMoment.sign_ne_zero':
        return ['Quot.sound','propext']
    if n.endswith(('.affineLift_nonzero','.numberPoint_ne_zero','.ofComplex._proof_1')):
        return ['propext']
    return ['Quot.sound']

def index(s,d,p):
    new=set(s['groups']['proved'])
    rows=['# Arithmetic support and remaining types','',
        'The [kernel report](exact-audit.json) records each root type, level-sensitive replacement '
        'checks, declarations and residual proof dependencies. The arithmetic lemmas and support '
        'repairs carry no credit toward the count of 63 recovered historical theorems.','']
    for title, mapping in [('Directly convertible proofs',s['converted']),
                           ('Proofs after operation substitution',s['specialized'])]:
        rows+=['## '+title,'','These comparisons use the historical environment. The original names '
                'are excluded from the isolated count.','',
                '| Historical theorem | Isolated theorem |','|---|---|']
        for n,m in sorted(mapping.items()):
            rows+=['| '+chr(96)+n+chr(96)+' | '+chr(96)+m+chr(96)+' |']
        rows+=['']
    rows+=['## Nine open direct proofs reduced to single axiom references','',
        'Each remaining reference occurs in the old proof body. All its other dependencies pass the new checks. '
        'No open proof is imported into the verified environment.', '',
        '| Open proof | Remaining axiom |','|---|---|']
    for n,axes in sorted(s['residual_by_axiom'].items()):
        rows+=['| '+chr(96)+n+chr(96)+' | '+chr(96)+axes[0]+chr(96)+' |']
    rows+=['']
    names={m.removeprefix(NS):n for n,m in s['boundaries'].items()}
    rows+=['## The 23 supporting statements with clear types','',
           'The earlier theorem twoRules derives the 19 listed consequences and all '
           'eight arithmetic statements. The earlier equivalence fourRules retains two '
           'further multiset equalities. All four retained premises remain open.','',
           '| Role | Original name | Checked proposition |','|---|---|---|']
    for role,group in [('Premise',RETAINED[:2]),('Also open',RETAINED[2:]),('Consequence',DEDUCED)]:
        for m in group:
            rows.append('| '+role+' | '+chr(96)+names[m]+chr(96)+' | '+chr(96)+m+chr(96)+' |')
    rows+=['']
    for title,ns in [('Additional supporting declaration',s['new_support']),('Previously proved original statements',sorted(new)),
                     ('Previously unresolved common rational obligations',p['previous']['common_remaining']),
                     ('Other shared obligations',sorted(set(s['common'])-set(p['previous']['common_remaining']))),
                     ('Further checked obligations',sorted(set(p['supply']['selection']['helper'])-set(s['common']))),
                     ('Further checked declarations',sorted(set(s['supported'])-set(s['helper'])-new-set(s['new_support'])))]:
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
    rows += ['## Joint equivalences', '',
        'The list below links the historical conjunction to asymmetric compact readings, the four '
        'nonvanishing tests, the sign theorem and a relational test. The conjunction is assembled '
        'in the same order as the comparison table. Those equivalences require quotient soundness '
        'at universe 1 only. The table lists the earlier individual proofs, which have different dependencies.',
        '', '[Conjunction and proofs](Joint.lean) · [Cubic computation](Gate.lean)', '']
    rows += ['## Conditional kernel replay', '',
        'The comparison checks each historical statement and records the axioms reached by its proof. '
        'A separate kernel run takes these same principles as explicit proof arguments.', '',
        '| Historical theorem | Body | Type dependencies | Proof dependencies |',
        '|---|---|---|---|']
    for n in s['replays']:
        rows += ['| `'+n+'` | '+s['additional'].get(n,'Original')+' | '+
                 (', '.join(s['classification'][n]) or 'None')+' | '+', '.join(expected_refs(n))+' |']
    rows+=['']
    return '\n'.join(rows)+'\n'


def check():
    for f,h in PINS.items(): require(sha((HERE/f).read_bytes())==h,'changed file '+f)
    p=baseline()
    d,r=graph(p)
    s=plan(p,d,r)
    text=source(p,s)
    s.pop('body')
    a=json.loads((HERE/'exact-audit.json').read_bytes())
    require(a['archive']==CHART and a['sources']=={f:sha((HERE/f).read_bytes())
            for f in (*FILES,'archive.py','replay_exact.py','Discharge.lean','Verification.lean','Additive.lean','ProductsLift.lean','Cyclic.lean','Equality.lean','Gate.lean','Joint.lean')},'source checksums')
    old=p['previous']
    new=set(s['groups']['proved'])
    require(a['selection']==s and a['newly_proved']==[] and new==set(p['parent']['newly_proved']) and
        {k:len(v) for k,v in s['groups'].items()}==GROUPS and
        sorted(n for ns in s['groups'].values() for n in ns)==sorted(p['reach']['frontier']) and
        len(s['blocked'])==386 and new==set(s['fixes'])&set(s['blocked']),'historical partition')
    require(all(p['observed']['classes'][n]=='open_types' and p['rows'][n]['axioms']
                for n in new),'prior status')
    last=p['supply']['selection']
    require(set(last['fixes'].items())<=set(s['fixes'].items()) and
        set(last['helper']) == set(s['helper']) and set(last['roots']) < set(s['roots']) and
        set(PARENT)==set(p['scripts']) and last['groups']==s['groups'],'parent extension')
    require(len(s['common'])==113 and not s['common_remaining'] and len(old['common_remaining'])==33
        and set(old['common_remaining'])<=set(s['common']) and set(old['helper'])<=set(s['helper'])
        and len(set.union(*(set(xs) for xs in p['reach']['frontier_proofs'].values())))==470
        and set(old['fixes'].items())<=set(s['fixes'].items()),'support progression')
    require((HERE/'exact-input.txt').read_text()==text and sha(text.encode())==a['input_sha256'],'combined input')
    require((HERE/'exact-index.md').read_text()==index(s,d,p),'index')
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
    require(len(boundaries)==a['boundaries']==39 and set(boundaries.values())<=set(roots)
        and not set(boundaries)&set(table) and set(s['groups']['residual'])<=set(boundaries)
        and len([n for n in boundaries if p['ledger']['classes'].get(n,'').startswith('open_')])==11,
        'conditional targets')
    dirty=set().union(*(set(xs) for xs in backpaths(d,set(s['fixes']),AX).values()))
    require({n for n,ds in r.items() if not set(ds)&dirty}==new|set(s['groups']['residual']),
            'all prior open types checked')
    pending=set.union(*(set(xs) for xs in p['reach']['frontier_proofs'].values()))-set(s['helper'])
    clear={n for n in pending if not any(t and x in dirty for x,t in d[n][1].items())}
    require(len(clear)==23 and clear==set(boundaries)&pending and len(s['helper'])==253 and
        len(last['helper'])==253 and p['supply']['newly_proved']==[], 'support types')
    require({boundaries[n].removeprefix(NS) for n in clear}==set(RETAINED+DEDUCED)
        and len(DEDUCED)==19 and len(RETAINED)==4 and len(clear & set(s['groups']['residual']))==1
        and len(set(s['fixes'])-set(last['fixes']))==1,'joint reduction inventory')
    require(s['new_support']==['List.mem_append'] and set(s['supported'])-set(last['supported'])==
        {'List.mem_append'} and d['List.mem_append'][2], 'extra support')
    hits=s['converted']
    cases=s['specialized']
    require(len(hits)==17 and len(cases)==20 and dict(a['conversions'])==hits and
        dict(a['applications'])==cases and len(a['conversions'])==17 and len(a['applications'])==20 and
        not set(hits)&set(cases) and not (set(hits)|set(cases)|{'ExactComparison.input'})&set(table) and
        set(hits.values())|set(cases.values())<=set(roots) and
        all(roots[n][0]=='theorem' for n in list(hits.values())+list(cases.values())),
        'comparisons outside the replay')
    require(len(s['outstanding'])==2271 and set(hits)|set(cases)<=set(s['outstanding']) and
        len(s['prohibited'])==924 and [n for n,k in a['scan']]==s['outstanding'] and
        {n for n,k in a['scan'] if k in ('right','left','negative')}==set(hits) and
        Counter(k for n,k in a['scan'])=={'right':16,'negative':1,'different':85,'outside':2169},
        'historical survey')
    remaining=s['residual_by_axiom']
    require(len(remaining)==9 and set(remaining)<=clear and
        all(axes==sorted(set(d[n][1]) & dirty) for n,axes in remaining.items()) and
        {boundaries[n].removeprefix(NS) for n,axes in remaining.items() if axes==['propext']}==
            {'orderTarget','memLaw','nodupLaw'} and
        {boundaries[n].removeprefix(NS) for n,axes in remaining.items() if axes==['Quot.sound']}==
            {'unaryCompatibility','binaryCompatibility','consLaw','mapLaw','unionLaw','eraseLaw'},
        'direct axiom leftovers')
    require(all(NS+n in roots for n in ('quotientDouble','effectiveIffStable','quotientReject',
        'vanishingStable','sixCompletionLaws','completedExact','compareRepresentatives',
        'literalConsequences','remainingConsequences','permUnique','permMem','strictBefore','strictAfter')),
        'new reductions')
    require(s['eligible']==sorted(n for n,v in s['classification'].items() if v==['Quot.sound'])
        and Counter(tuple(v) for v in s['classification'].values())==
        {():8,('Quot.sound',):27,('Quot.sound','propext'):24,AX:2212},'exposure of open statements')
    previous=p['previous_recovery']['selection']
    require(set(previous['replays'])<set(s['replays']) and len(previous['replays'])==21 and
        previous['classification']==s['classification'] and
        set(previous['additional'].items())<=set(s['additional'].items()),'parent coverage')
    require([n for n,*_ in a['reductions']]==s['replays'] and len(s['replays'])==35 and
        all(m=='Conditional.'+n and m in table and table[m][0]=='theorem' and n not in table and t.strip()
            and sorted(refs)==expected_refs(n) for n,m,t,*refs in a['reductions']), 'conditional replay')
    require(set(s['replays'])==set(s['eligible'])|set(s['groups']['residual']) and
        all((('Conditional.'+n)==m if us else n==m) and table[m][0]==k for n,m,k,*us in a['details'])
        and len({n for n,*_ in a['details']})==len(a['details']) and
        {n for n,*_ in a['details']}>=set(s['replays']), 'proof variable threading')
    levels={n:ls for n,m,k,*ls in a['details']}
    require(all(sorted(levels[n])==['1' if t=='Quot.sound' else t for t in expected_refs(n)]
            for n in s['replays']) and
        len([n for n,us in levels.items() if us]) == 146 and
        all('Conditional.'+n in table for n in s['additional'].values()) and
        set(s['replays'])&set(s['converted'])=={n for n in s['converted']
            if n.startswith('Concise.FrameCompletionExtension.auxiliaryFrame')} and
        all(p['rows'][n]['axioms']==sorted(AX) for n in s['additional']),
        'single universe and exact comparison checks')
    raw={NS+n for n in ('sqAbs','sqPos','normGap','rawInverse','inverseGap','noRawInverse','exactInverseGap')}
    additions={m for n,m,*_ in a['details']}
    prior={n for n,k,m in p['prior']['table']}
    require(set(s['roots'])-set(previous['roots'])==raw and
        all(not roots[n][2] for n in raw) and not additions & prior and
        set(table)-prior-additions == raw|{'Rat.semigroup','Rat.instSup'} and
        levels[NS+'Lifted.signBoundary']==['1'] and
        levels[NS+'Lifted.productNe']==['1'] and
        levels[NS+'Lifted.noInverseZero']==['1'] and
        len(additions)==len(a['details']) and
        set(s['additional'])=={n for n in s['replays'] if '.eq_' not in n},'comparison supplement')
    joint=['movement','eqEight','jointProof','eightAll','pointAll','momentAll','metricAll','chartAll','signAll','geometricAll']
    bridges=[NS+'Lifted.'+n for n in joint]
    require([n for n,m,t in a['bridges']]==bridges and
        all('Conditional.'+n==m and m in table and t.strip() and levels[n]==['1']
            for n,m,t in a['bridges']) and
        a['conversion_at']==[], 'operator equivalences')
    old_names=set(n for n,k,m in p['earlier']['table'])
    require(old_names<=set(table) and p['earlier']['reductions']==a['reductions'] and
        p['earlier']['selection']==s, 'pinned parent coverage')
    require(re.findall(r'\(oldType% (Concise\.[^ )]+)\)',(HERE/'Joint.lean').read_text().split('theorem jointProof')[0])
        == s['replays'], 'conjunction scope')
    print('Checked ten joint equivalences under quotient soundness alone, including all 35 historical targets.')
    print('Verified 35 conditional replays covering all 27 single-rule types and 8 clear types.')
    print('Proof dependencies were quotient soundness alone for 30, propext alone for 4 and both for 1.')
    lines=(HERE/'exact-replay.log').read_text().splitlines()
    require(lines==['Corrupted equivalence rejected']+a['memberships'] and len(lines)==4 and
        all(any(l.startswith(f'Verified {count} {tag} memberships each') and 'universally under WholeComparison' in l
        for l in a['memberships']) for tag in ('verified-bit','first-step and all radial fixed-state','finite-depth')),
        'membership checks')
    print('Verified all 113 common Cauchy support obligations and',len(s['helper']),'of 470 total.')
    print('Retained the previous additional support theorem and 17 direct plus 20 specialized historical comparisons.')
    print('Verified 39 conditional targets at their original types and universe parameters.')
    print('No new historical credit. 63 original proofs retained, 323 outstanding targets.')
    print('Saved replay verified for',count,'proofs with zero imports, zero trust and no axiom declarations.')

if __name__=='__main__':
    check()

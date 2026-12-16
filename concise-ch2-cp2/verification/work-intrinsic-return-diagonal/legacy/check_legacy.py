"""Check the exact declarations and archived zero-trust replay without loading Lean."""
from collections import Counter
from replay_legacy import HERE,PIN,assemble,json,require,sha

def main():
    src,names,targets=assemble()
    d=json.loads((HERE/'legacy-audit.json').read_bytes())
    require(d['archive']==PIN and d['input_sha256']==sha(src.encode()) and
            (HERE/'legacy-input.txt').read_text()==src,'combined input')
    require(d['targets']==targets and d['newly_proved']==[] and
            Counter(k for _,k in targets.values())==Counter(open_types=8,open_filtered=153,open_search=2,open_repaired=9)
            and d['boundaries']==172,'type comparison')
    table={n:(k,m) for n,k,m in d['table']}
    count=Counter(k for k,_ in table.values())
    require(len(table)==len(d['table']) and not set(count)-set(
        'theorem definition constructor inductive recursor quotient opaque'.split()),'allowed declarations')
    require(d['imports']==d['trust']==0 and d['checked']==7556 and len(table)==7341 and count['theorem']==4606, 'kernel')
    blocked={'Classical.choice','propext','Quot.sound','sorryAx'}|set(targets)
    require(not blocked.intersection(table) and all(n in table for n,_ in targets.values()),'support')
    require([n for n,k,t,a in d['roots'] if not a and t and table[n][0]==k]==names
            and len(names)==len(d['roots'])==38 and sum(table[n][0]=='theorem' for n in names)==21,'root inventory')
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
    def refs(*numbers):
        return {ns+f't{i:03d}' for i in numbers}
    eight=base-refs(34,48,50)
    require(conjuncts('eight')==eight and len(eight)==8 and
            '(eight ∧ t048.{0} ∧ eliminate ∧ diagonals ∧ anchors ∧ proofRule)' in src and
            '(eight ∧ eliminate ∧ proofRule ∧ bitTable)' in src, 'precise criteria')
    require(conjuncts('seven')==refs(1,36,42,45,47,49,54) and not conjuncts('remaining')
            and '(seven ∧ remaining) ↔ filtered ∧ Recovery.derivation ∧ Recovery.complete ∧ residual' in src,
            'seven and remaining conditions')
    require(not conjuncts('focused') and '(seven ∧ focused) ↔ filtered ∧ Recovery.derivation ∧ Recovery.complete ∧ residual' in src,
            'focused equivalence')
    require('emptySections ∧ focusedRows ∧ arrows ∧' in src and
            'neutral ∧ longRuns ∧' in src and 'thin xs →' in src and
            'exception a → ∀ l r : List A' in src,'reduced tests')
    require(conjuncts('five')==refs(36,42,45,49,54) and not conjuncts('language')
            and '(five ∧ language) ↔ filtered ∧ Recovery.derivation ∧ Recovery.complete ∧ residual' in src,
            'language equivalence')
    require('controls ∧ positiveSections ∧ mixedLabels ∧' in src and
            'emptySections ∧ languageRows ∧ arrows' in src and
            'relevant xs f → outsideLabels xs f' in src,'language tests')
    def rep(*numbers):
        return {ns+f'r{i}' for i in numbers}
    repairs={m for m,k in targets.values() if k=='open_repaired'}
    require(repairs==rep(*range(1,10)) and 'saved := .defnInfo {v with value := q.type}' in src and
            'old.levelParams == c.levelParams' in src and 'expanded == old.type' in src,
            'original nine signatures')
    require('(five ∧ diagonalRemainder) ↔' in src and
            '(filtered ∧ Recovery.derivation ∧ Recovery.complete ∧ residual) ∧ nine.{0}' in src and
            'zeroLaw ∧ natEnds ∧ thinFinite' in src and 'nine.{u} ↔ r1' in src and
            'r3.{u} ↔ shortVector.{u}' in src and 'r1 ↔ thinFinite' in src,'joint claims')
    size={'vectorFrom':263,'negativeFrom':399,'nineExact':466,'vectorLabel':243,'consMeaning':262,
          'shortExact':291,'finiteCover':280,'finiteForm':327,'failedForm':26,'finitePair':331,
          'uniformSplit':245,'splitExact':337,'slotPair':264,'slotRepeat':266,'slotFalse':273,
          'slotNil':284,'slotAtoms':284,'slotNatural':282,'combinedExact':2668}
    expect={
        'vectorFrom':refs(47)|rep(1,3),'negativeFrom':refs(1)|rep(2),'nineExact':refs(1,47)|repairs,
        'vectorLabel':refs(1,36,47),'consMeaning':refs(47),'shortExact':refs(1,36,47)|rep(3),
        'finiteCover':refs(),'finiteForm':refs(1,36,47),'failedForm':refs(),'finitePair':refs(1,36,47),
        'uniformSplit':refs(36,47),'splitExact':refs(1,36,47)|rep(1),
        'slotPair':refs(36,47),'slotRepeat':refs(36,47),'slotFalse':refs(1,36,47),
        'slotNil':refs(1,36,47),'slotAtoms':refs(1,36,47),'slotNatural':refs(1,36,47)}
    require(len(d['scopes'])==len(size) and {n for n,_ in d['scopes']}==
            {ns+n for n in size},'scopes')
    for n,items in d['scopes']:
        deps=set(items)
        key=n.removeprefix(ns)
        require(n in deps and len(items)==len(deps)==size[key] and deps<=set(table),key+' closure')
        require(not {ns+'commonValue',ns+'identify'} & deps,key+' hypotheses')
        require((ns+'eliminate' in deps)==(key in ('negativeFrom','nineExact','vectorLabel','shortExact',
                'finiteForm','finitePair','splitExact','combinedExact')),key+' DNE statement')
        if key=='combinedExact':
            require(deps.issuperset(m for m,k in targets.values()),'joint closure')
            require(all(ns+r in deps for r in ('rowsAll','rowsOf','exprTests','contactExact',
                    'anchorTest','proofExact','proofRule','ordinaryRows','rowClosure','sparseRows',
                    'remaining','seven','residualExact','leafExact','appendExact','compress','runs',
                    'sevenExact','bitsExact','runsExact','focusedExact','copiesAppend','focusRow','prune',
                    'trueUnion','trueFalse','thin','focusedRows','focused','focusExact','five','language',
                    'controlZero','controlDNE','sectionExact','mixedLabels','positiveSections','languageRows',
                    'liftSections','labelFailure','labelEquality','finiteFailure','finiteSection',
                    'branchLeft','branchRight','languageExactRows','outsideLabels','languageExact',
                    'nineExact','negativeFrom','vectorFrom','slotOf','slotNil','slotAtoms','slotNatural',
                    'thinFinite','finiteForm','finitePair','uniformSplit','splitExact','diagonalRemainder')),
                    'joint reduction')
        else:
            require(not any(table[m][0] in ('quotient','opaque') for m in deps),'subproof boundary')
            require(deps&(helpers|repairs)==expect[key],key+' helper dependency')
            require(not {ns+'six',ns+'rowsOf',ns+'tableOf',ns+'rowTable',ns+'rowsAll'} & deps,
                    key+' no appeal to prior list conclusion')
    log=(HERE/'legacy-replay.log').read_text().splitlines()
    corrupt=['Corrupted proof rejected '+n for n in names if table[n][0]=='theorem']
    require(log[:-3]==corrupt,'corrupted controls')
    for i,law in enumerate(('verified-bit','first-step and all radial fixed-state','finite-depth')):
        require(log[-3+i].startswith('Verified '+str(count['theorem'])+' '+law+' memberships each ') and
                log[-3+i].endswith('universally under WholeComparison'),'recording')
    print('Checked 172 historical types, the nine repairs and the joint finite split reduction. Zero new unconditional credits.')
    print('Checked',d['checked'],'declarations with',count['theorem'],'submitted proofs.')
if __name__=='__main__':
    main()

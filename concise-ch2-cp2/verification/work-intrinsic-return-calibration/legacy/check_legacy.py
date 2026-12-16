"""Check the exact declarations and archived zero-trust replay without loading Lean."""
from collections import Counter
from replay_legacy import HERE,PIN,STANDARD,assemble,json,require,sha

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
    require(d['imports']==d['trust']==0 and d['checked']==7613 and len(table)==7398 and count['theorem']==4637, 'kernel')
    blocked={'Classical.choice','propext','Quot.sound','sorryAx'}|set(targets)
    require(not blocked.intersection(table) and all(n in table for n,_ in targets.values()),'support')
    require([n for n,k,t,a in d['roots'] if not a and t and table[n][0]==k]==names
            and len(names)==len(d['roots'])==30 and sum(table[n][0]=='theorem' for n in names)==23,'root inventory')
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
    require(conjuncts('schemes')==helpers-conjuncts('arithmetic') and
            len(conjuncts('schemes'))==34 and
            't047.{v,w} ∧ arithmetic.{u} ∧ nine.{u}' in src and
            't036.{v}' in src and 't050.{v}' in src and
            'archive ∧ schemes.{u,u+1,u+1}' in src, 'universe coverage')
    require('archive ↔ nameTest.{0} K ∧ literalTests' in src and
            'nameTest.{u} K ↔ eliminate ∧ dependentExt.{u}' in src and
            'diagonalArchive.{u} ↔ nameTest.{u} K' in src,'calibration signatures')
    require(d['comparison']==dict(source_sha256=sha(STANDARD.encode()),
            axioms=['Classical.choice','Quot.sound','propext']) and
            'standardComparison : archive ∧ schemes.{u,v,w}' in STANDARD and
            'standardComparison' not in src and ns+'standardComparison' not in table,'standard comparison')
    size={'detectDNE':44,'detectMaps':68,'detectExact':75,'sortMaps':13,'lowerSmall':10,
          'mixedFunction':15,'finiteByEquality':259,'archiveUnder':2532,'schemeList':128,
          'schemeDivision':434,'schemeUpper':2483,'archiveStrong':2487,'diagonalUnder':2546,
          'arbitraryLevels':2545,'nameLower':39,'nameUpper':18,'nameExact':95,'nameCalibration':2553,
          'constantControls':88,'positiveMaps':72,'exactCalibration':2700,'literalConsequence':2717,
          'invisibleMove':42}
    expect={'mixedFunction':refs(47),'finiteByEquality':rep(1),'schemeList':refs(48),
            'schemeDivision':refs(111),'constantControls':refs(1)}
    using_identify={'mixedFunction','finiteByEquality','archiveUnder','schemeList','schemeDivision',
                    'schemeUpper','diagonalUnder','arbitraryLevels','nameCalibration','literalConsequence'}
    archive_scopes={'archiveUnder','schemeUpper','archiveStrong','diagonalUnder','arbitraryLevels',
                    'nameCalibration','exactCalibration','literalConsequence'}
    require(len(d['scopes'])==len(size) and {n for n,_ in d['scopes']}==
            {ns+n for n in size}=={n for n in names if table[n][0]=='theorem'},'scopes')
    for n,items in d['scopes']:
        deps=set(items)
        key=n.removeprefix(ns)
        require(n in deps and len(items)==len(deps)==size[key] and deps<=set(table),key+' closure')
        require(ns+'commonValue' not in deps and
                (ns+'identify' in deps)==(key in using_identify),key+' logical boundary')
        if key in archive_scopes:
            require(deps.issuperset(m for m,k in targets.values()),'joint closure')
        else:
            require(not any(table[m][0] in ('quotient','opaque') for m in deps),'subproof boundary')
            require(deps&(helpers|repairs)==expect.get(key,set()),key+' helper dependency')
        checks={'exactCalibration':('combinedExact','nameExact','constantControls','positiveMaps',
                                     'detectDNE','detectMaps','literalTests','mapDiagonals'),
                'arbitraryLevels':('sortMaps','mixedFunction','schemeUpper','archiveUnder',
                                    'schemeList','schemeDivision','detectExact','lowerSmall'),
                'nameCalibration':('nameLower','nameUpper','archiveStrong','diagonalUnder')}
        require(all(ns+r in deps for r in checks.get(key,())),key+' calibration closure')
    log=(HERE/'legacy-replay.log').read_text().splitlines()
    corrupt=['Corrupted proof rejected '+n for n in names if table[n][0]=='theorem']
    require(log[:-3]==corrupt,'corrupted controls')
    for i,law in enumerate(('verified-bit','first-step and all radial fixed-state','finite-depth')):
        require(log[-3+i].startswith('Verified '+str(count['theorem'])+' '+law+' memberships each ') and
                log[-3+i].endswith('universally under WholeComparison'),'recording')
    print('Checked 172 historical types, involution detection and polymorphic calibration. Zero new unconditional credits.')
    print('Checked',d['checked'],'declarations with',count['theorem'],'submitted proofs.')
if __name__=='__main__':
    main()

"""Assemble a separate replay of the proof-search and finite-rule comparisons."""
import csv
import re
from pathlib import Path
from core.prepare import declarations, inventory, require
from core.replay_inputs import SYNTAX, LOCAL
from logic import check as literals

HERE = Path(__file__).resolve().parent
LOGIC = HERE.parent/'logic'
MODULES = {
    'FoldSearch':['SearchExtremes'],
    'FoldReturn':['SignedExactSentence','FoldSearch','RowRecovery'],
    'FoldTable':['FoldReturn','SignedExactTableSlice'],
    'FoldUnit':['SignedExactScale','SignedExactTableSlice'],
    'FoldUnitSearch':['FoldTable','FoldUnit'],
    'FoldReciprocity':['SignedExactMiddle'],
    'FoldPairing':['SignedExactMiddle'],
    'FoldAdjoint':['FoldPairing'],
    'FoldOrthogonal':['FoldAdjoint','SignedExactQuiet','SignedExactSentence','UnitCarry'],
    'FoldLevels':['FoldOrthogonal','SignedExactExchangeReturn'],
    'FoldZero':['FoldOrthogonal'],
    'FoldStore':['FoldOrthogonal','ClosureStore','NativePairedActionsRelabel'],
    'FoldGrowth':['FoldStore','SignedExactTableSlice'],
    'FoldRenew':['FoldLevels','SignedUnitGrowth','ScriptSignImages'],
    'FoldBatch':['FoldRenew','FoldStore','SignedColumnCriterion'],
    'FoldCenter':['SignedExactMiddle','SignedUnitBound'],
    'FoldTwice':['FoldCenter'],
    'FoldEcho':['SignedExactAdmission','ClosureAll','PairRoots'],
    'FoldOrbits':['FoldEcho','NativeTotalTransfer'],
    'FoldRecorded':['FoldOrbits','ClosureStore'],
    'FoldSparse':['FoldTwice','SignedExactTableDirection'],
    'FoldReproduce':['FoldRecorded','FoldSparse','SignedExactTableSlice'],
    'FoldColumn':['FoldReproduce','NativeOrbitReturnBase'],
    'FoldRetention':['FoldLevels','FoldReproduce','FoldGrowth'],
    'FoldMatching':['FoldRetention'],
    'FoldAdmitted':['FoldMatching','SignedNameInput','SignedPrior','ReturnKeepExpand','ReturnKeepFill','NativeTotalSite','NativeTotalReverse'],
    'FoldAdmission':['FoldAdmitted','SignedExactSingle','IntrinsicRowsAcross'],
    'FoldClosure':['FoldAdmission','SignedNameAlias'],
    'FoldHistory':['FoldClosure','FoldMatching','SignedPrior'],
    'FoldGramAlgebra':['FoldHistory','SignedTrace','SignedInterior','SignedMatrix','SignedPacket','SignedCycles'],
    'FoldGramMatrix':['FoldGramAlgebra'],
    'FoldGramIdentity':['FoldGramMatrix','SignedExactGeometry'],
    'FoldGramRecord':['FoldGramIdentity','SignedReturn','SignedExactSelection'],
    'FoldRoute':['FoldHistory','SignedExactBits'],
}
ORDER = list(MODULES)+['ReturnFiniteRules','MixedRows','ComparisonCore']


def comparison():
    """Recreate the two polymorphic test signatures from the pinned ledger.
    Keep the comparison through mixedTailTransport, with explicit parameters
    for the remaining historical clauses. Exclude the Mathlib instantiation.
    """
    literals.pins()
    literals.sources(verbose=False)
    legacy=(literals.LAB/'prior/legacy-input.txt').read_text()
    boundary=(literals.LAB/'Boundary.lean').read_text()
    def block(text,start):
        require(text.count('\n'+start)==1,start)
        return start+text.split('\n'+start,1)[1].split('\n\n',1)[0]
    tests={}
    for n in ('t036','t050'):
        name=block(legacy,'def '+n+' : Prop := oldType% ').split('oldType% ',1)[1].splitlines()[0]
        tests[name]=n
    with literals.LEDGER.open() as f:
        rows={r['name']:r for r in csv.DictReader(f,delimiter='\t') if r['name'] in tests}
    require(rows.keys()==tests.keys(),'missing historical signatures')
    definitions=[]
    for name,short in tests.items():
        sig=rows[name]['historical_statement']
        title,body=sig.split(' : ',1)
        require(title=='@'+name+'.{u_1}' and rows[name]['checked_type_axioms']=='none',name)
        if short=='t036':
            # The printed ledger names two unused binders. Alpha-rename them only.
            body=body.replace('[i : Nonempty.', '[_i : Nonempty.').replace('(∀ (a : α), b)', '(∀ (_a : α), b)')
        definitions.append('def '+short+' : Prop := '+body)
    fragment=(LOGIC/'Comparison.lean').read_text().split('def tailRemainder')[0]
    parts=['namespace Concise.Front','universe u_1',block(legacy,'def dependentExt : Prop :='),
           '#print axioms dependentExt','end Concise.Front',
           'namespace Concise.Front.Filter','universe u_1',*definitions,
           block(legacy,'def eliminate : Prop :='),block(legacy,'theorem splitTruth '),
           block(legacy,'def diagEq '),block(legacy,'def labelled '),
           block(legacy,'def mixedLabels : Prop :='),block(legacy,'def mapDiagonals : Prop :='),
           boundary.split('def finiteLaws')[0],fragment]
    names=[n for n in re.findall(r'^(?:theorem|def) (\w+)', '\n'.join(parts),re.M) if n!='dependentExt']
    require(names==['t036','t050','eliminate','splitTruth','diagEq','labelled','mixedLabels',
                    'mapDiagonals','nilAll','finiteInputs','mixedTailReduced','mixedTailExact',
                    'mixedTailTransport'], 'unexpected extracted test')
    return '\n\n'.join(parts)+'\n'+''.join('#print axioms '+n+'\n' for n in names)+'end Concise.Front.Filter\n'


def material():
    require(set(MODULES)=={p.stem for p in HERE.glob('*.lean')},'fold module coverage')
    sections,names=[],{}
    for module in ORDER:
        if module=='ComparisonCore':
            raw=comparison()
            imports=[]
        else:
            base=HERE if module in MODULES else LOGIC if module=='MixedRows' else literals.LAB
            raw=(base/(module+'.lean')).read_text()
            imports=MODULES.get(module,['ReturnFiniteRules'] if module=='MixedRows' else ['Init'])
        require(re.findall(r'^import (\w+)$',raw,re.M)==imports,'wrong imports '+module)
        inventory({module:raw})
        for name,(line,kind,vis) in declarations(raw).items():
            require(vis=='public' and name not in names and kind in ('def','theorem'),name)
            names[name]=(module,line,kind)
        code=re.sub(r'\A(?:import [\w.]+\n)+','',raw).replace(SYNTAX,LOCAL)
        code=re.sub(r'^#print axioms (\w+)$',r'-- audited \1',code,flags=re.M)
        require(not re.search(r'\b(?:Mathlib|Drk|sorry|admit|axiom|partial|unsafe|classical|'
                              r'noncomputable|propext|funext|Quot|Classical)\b|^#',code,re.M),module)
        sections.append('-- fold '+module+'\n'+code)
    return sections,names

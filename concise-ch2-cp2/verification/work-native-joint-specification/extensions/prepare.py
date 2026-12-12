from pathlib import Path
import hashlib,json,re
D=Path(__file__).resolve().parent;L=D.parent/'logic';sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
s=(L/'NativeJointDerivation.lean').read_text()
a=s.index('inductive Derivation :');b=s.index('\ndef ContextHolds')
constructors=s[a:b].replace('Derivation Γ','Derivation inferRule Γ').replace('Derivation (','Derivation inferRule (')
constructors=constructors.replace('inductive Derivation :','inductive Derivation {RuleCode : Type u} (inferRule : RuleInference RuleCode) :').replace('→ Type where','→ Type u where')
constructors+='\n  | rule (code : RuleCode) : inferRule Γ Δ code = some p → Derivation inferRule Γ Δ p\n'
sound=s[s.index('theorem sound '):s.index('\nend Concise.NativeJointDerivation')]
sound=sound.replace('theorem sound (ops : ScalarOps Scalar) (d : Derivation Γ Δ p)', 'theorem sound (ops : ScalarOps Scalar) (hr : RuleSound (Index := Index) ops inferRule)\n    (d : Derivation inferRule Γ Δ p)')
sound=sound.replace('  | hyp =>','  | rule code hi => exact hr _ _ code _ hi ρ h\n  | hyp =>')
sound=sound.replace('theorem closed_sound (ops : ScalarOps Scalar) (d : Derivation [] [] p)', 'theorem closed_sound (ops : ScalarOps Scalar)\n    (hr : RuleSound (Index := Index) ops inferRule) (d : Derivation inferRule [] [] p)')
sound=sound.replace(':= sound ops d .nil True.intro',':= sound ops hr d .nil True.intro')
header='''import NativeJointDecidable

/-! Generic logical checking with explicitly sound model rule systems. A rule
code contains syntax/certificates, and inference may inspect the exact current
binder and hypothesis context. This module supplies no geometric or algebraic
rule system. Existing logical constructors and freshness conditions are kept.
-/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointExtensible
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning NativeJointSubstitution
open NativeJointDerivation (shiftContext ContextHolds shiftContext_holds)
universe u v

abbrev RuleInference (RuleCode : Type u) :=
  (Γ : List Ty) → List (TypedFormula Γ) → RuleCode → Option (TypedFormula Γ)

/-- Soundness is a property of the chosen rule system in the chosen model,
for every context and every actual environment satisfying its hypotheses. -/
def RuleSound {RuleCode : Type u} {Scalar Index : Type v}
    (ops : ScalarOps Scalar) (inferRule : RuleInference RuleCode) : Prop :=
  ∀ (Γ : List Ty) (Δ : List (TypedFormula Γ)) (code : RuleCode) (p : TypedFormula Γ),
    inferRule Γ Δ code = some p → ∀ (ρ : Env Scalar Index Γ),
      ContextHolds ops ρ Δ → evalFormula ops p ρ

'''
(D/'NativeJointExtensible.lean').write_text(header+constructors+'\nvariable {RuleCode : Type u} {inferRule : RuleInference RuleCode}\n\n'+sound+'\nend Concise.NativeJointExtensible\n')
s=(L/'NativeJointProofChecker.lean').read_text();a=s.index('inductive Proof where');b=s.index('\ndef castProof')
p=s[a:b];p=re.sub(r'\bProof\b','Proof RuleCode',p);p=p.replace('inductive Proof RuleCode where','inductive Proof (RuleCode : Type u) where');p+='\n  | rule : RuleCode → Proof RuleCode\n'
tail=s[b:s.index('\nend Concise.NativeJointProofChecker')]
tail=tail.replace('Derivation Γ','Derivation inferRule Γ').replace('Proof)', 'Proof RuleCode)').replace('    Proof →','    Proof RuleCode →')
tail=tail.replace('def castProof (p', 'def castProof (inferRule : RuleInference RuleCode) (p')
tail=tail.replace('def lookupHyp (Γ', 'def lookupHyp (inferRule : RuleInference RuleCode) (Γ')
tail=tail.replace('lookupHyp Γ', 'lookupHyp inferRule Γ')
tail=tail.replace('def checkTyped (Γ','def checkTyped (inferRule : RuleInference RuleCode) (Γ')
tail=re.sub(r'(?<!def )\bcheckTyped (Γ|\(a|\[\])',r'checkTyped inferRule \1',tail)
tail=re.sub(r'(?<!def )\bcastProof ', 'castProof inferRule ',tail)
tail=tail.replace('  | .hyp n => do','  | .rule code =>\n      match hi : inferRule Γ Δ code with\n      | none => none\n      | some q => castProof inferRule p q (.rule code hi)\n  | .hyp n => do')
tail=tail.replace('def check (proof', 'def check (inferRule : RuleInference RuleCode) (proof')
tail=tail.replace('theorem check_sound (ops : ScalarOps Scalar) (proof', 'theorem check_sound {RuleCode : Type u} {inferRule : RuleInference RuleCode}\n    (ops : ScalarOps Scalar)\n    (hr : RuleSound (Index := Index) ops inferRule) (proof')
tail=tail.replace('(h : check proof formula = true)', '(h : check inferRule proof formula = true)')
tail=tail.replace('closed_sound ops d','closed_sound ops hr d')
tail=tail.replace('(.eqSubst q equality premise)', '(Derivation.eqSubst (s := s) (t := t) q equality premise)')
header='''import NativeJointExtensible

/-! Every nested logical node is checked recursively using the same explicitly
provided inference procedure. Rule leaves are accepted only for the exact typed
conclusion inferred in their current binder and hypothesis contexts. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointExtensible
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning NativeJointSubstitution
open NativeJointDerivation (shiftContext)
universe u

'''
(D/'NativeJointExtensibleChecker.lean').write_text(header+p+'\nvariable {RuleCode : Type u}\n'+tail+'\nend Concise.NativeJointExtensible\n')
(D/'derivation-origin.json').write_text(json.dumps({'predecessors':{str(p):sha(p) for p in [L/'NativeJointDerivation.lean',L/'NativeJointProofChecker.lean']},'scope':'Copy all22 logical derivation constructors and21 checker tags with an inference parameter throughout; add one exact inferred-rule leaf. No old source writes.'},indent=2)+'\n')

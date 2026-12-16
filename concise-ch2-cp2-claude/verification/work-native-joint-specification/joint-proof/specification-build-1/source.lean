import NativeJointOutputExistenceCertificate
import NativeJointRelationUniquenessCertificate
import NativeJointCompanionCertificate
import NativeJointBooleanCheckerSoundness

/-! Assembly of the unchanged literal joint sentence from explicit raw proofs.
The existential companion is shared by the constructed output and its entire
uniqueness proof. This module introduces no additional inference rule. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointSpecificationCertificate
open NativeJointSyntax NativeJointExtensible NativeJointSentence
open NativeJointCertificateBuilders
abbrev RuleCode := NativeJointFiniteAdjointCertificate.RuleCode
abbrev P := Proof RuleCode
abbrev inferRule := NativeJointFiniteAdjointCertificate.inferRule

def sharedData (s mu : Term) : Formula :=
  .conj (companionRelation s mu) (NativeJointRelationUniquenessCertificate.companionUnique s mu)

/-- Exact proof of the constructed relation, using the current local hypotheses
for input generation/admission and the chosen companion's defining equations. -/
def constructedRelation (Γ : List Ty) (face s mu : Term)
    (inputHyp companionHyp : Nat) : Option P := do
  let (_, proof) ← specialize Γ NativeJointOutputExistenceCertificate.sentence
    [face,s,mu] NativeJointOutputExistenceCertificate.certificate
  let gen := generated face s
  let adm := admitted face s
  let comp := companionRelation s mu
  let uniq := NativeJointRelationUniquenessCertificate.companionUnique s mu
  return .impElim comp
    (.impElim adm (.impElim gen proof (.conjLeft adm (.hyp inputHyp)))
      (.conjRight gen (.hyp inputHyp)))
    (.conjLeft uniq (.hyp companionHyp))

/-- Context [candidate,companion,state,face], hypotheses [candidate relation,
companion equations and uniqueness,input generation and admission]. -/
def uniqueCandidate : Option P := do
  let face := Term.bound 3
  let s := Term.bound 2
  let mu := Term.bound 1
  let candidate := Term.bound 0
  let witness := NativeJointOutputExistenceCertificate.outputWitness s mu
  let Γ := [outputTy,pointTy,stateTy,.boolean]
  let pure : P := mapRule (fun impossible => Empty.elim impossible)
    NativeJointRelationUniquenessCertificate.certificate
  let (_, proof) ← specialize Γ NativeJointRelationUniquenessCertificate.sentence
    [face,s,mu,candidate,witness] pure
  let uniq := NativeJointRelationUniquenessCertificate.companionUnique s mu
  return .impElim (relation face s witness)
    (.impElim (relation face s candidate)
      (.impElim uniq
        (.impElim (generated face s) proof (.conjLeft (admitted face s) (.hyp 2)))
        (.conjRight (companionRelation s mu) (.hyp 1)))
      (.hyp 0))
    (← constructedRelation Γ face s mu 2 1)

/-- Context [companion,state,face], hypotheses [shared companion data,input]. -/
def withCompanion : Option P := do
  let face := Term.bound 2
  let s := Term.bound 1
  let mu := Term.bound 0
  let Γ := [pointTy,stateTy,.boolean]
  return .exIntro (NativeJointOutputExistenceCertificate.outputWitness s mu)
    (.conjIntro (← constructedRelation Γ face s mu 1 0)
      (.allIntro (.impIntro (← uniqueCandidate))))

/-- Context [state,face], with the exact combined input premise. -/
def body : Option P := do
  let face := Term.bound 1
  let s := Term.bound 0
  let Γ := [stateTy,.boolean]
  let compProof : P := mapRule (fun code => .inl (.inl code))
    NativeJointCompanionCertificate.certificate
  let (claim, proof) ← specialize Γ NativeJointCompanionCertificate.sentence
    [direction s,phase s] compProof
  let .imp norm (.ex a compBody) := claim | none
  let .conj kernelEq (.conj phaseEq _) := admitted face s | none
  let normProof : P := .conjRight phaseEq
    (.conjRight kernelEq (.conjRight (generated face s) (.hyp 0)))
  return .exElim a compBody (.impElim norm proof normProof) (← withCompanion)

def certificate : P := .allIntro (.allIntro (.impIntro (body.getD .truth)))

theorem builder_succeeded : body.isSome = true := by decide +kernel
/-- The complete unchanged sentence is checked by the sound Boolean evaluator;
its proof tree still consists of the same generic logical and algebraic rules. -/
theorem accepted : NativeJointBooleanChecker.check inferRule certificate
    NativeJointSentence.sentence = true := by decide +kernel

end Concise.NativeJointSpecificationCertificate

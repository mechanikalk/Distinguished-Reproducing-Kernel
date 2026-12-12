import NativeJointFiniteAdjointCertificate
import NativeJointSentence

/-! A raw certificate constructing the full output relation from a supplied
shared companion and the unchanged generated/admitted input conditions. The
content family is the actual adjoint pullback. Each finite presentation is
eliminated locally, and its mapped list supplies the generated output witness.
Every presentation clause uses the same companion and the exact trace entries.
No source Specification theorem is used as an inference rule. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointOutputExistenceCertificate
open NativeJointSyntax NativeJointElaboration NativeJointExtensible NativeJointSentence
open NativeJointCertificateBuilders
abbrev P := Proof NativeJointFiniteAdjointCertificate.RuleCode

def q00 (s mu : Term) : Term := .add (pair00 (direction s) mu) (trace (direction s) mu)
def q01 (s mu : Term) : Term := pair01 (direction s) mu
def q10 (s mu : Term) : Term := pair10 (direction s) mu
def q11 (s mu : Term) : Term := .add (pair11 (direction s) mu) (trace (direction s) mu)
def adjointReturn (s mu z : Term) : Term :=
  NativeJointAdjointCertificate.applyAdjoint (q00 s mu) (q01 s mu) (q10 s mu) (q11 s mu) z
def returnedKernel (s mu : Term) : Term :=
  lambda 9 pointTy (lambda 10 pointTy
    (.app (.app (inputKernel s) (applyReturn (direction s) mu (.free 9)))
      (applyReturn (direction s) mu (.free 10))))
def pullbackSection (s mu f : Term) : Term :=
  lambda 97 pointTy (.app f (adjointReturn s mu (.free 97)))
def pulledContent (s mu : Term) : Term :=
  lambda 95 .index (pullbackSection s mu (content s (.free 95)))
def outputWitness (s mu : Term) : Term :=
  let k := returnedKernel s mu
  .pair k (.pair k (.pair (phase s)
    (.pair (applyReturn (direction s) mu (direction s)) (pulledContent s mu))))
def mapRows (s mu rows : Term) : Term :=
  .map rows (abstractTerm 96 0
    (.pair (.fst (.free 96)) (applyReturn (direction s) mu (.snd (.free 96)))))

def sentence : Formula :=
  all 50 .boolean (all 51 stateTy (all 52 pointTy
    (.imp (generated (.free 50) (.free 51))
      (.imp (admitted (.free 50) (.free 51))
        (.imp (companionRelation (.free 51) (.free 52))
          (relation (.free 50) (.free 51) (outputWitness (.free 51) (.free 52))))))))

/-- Shift a constructed, closed-in-context payload under one new binder. The
fresh construction variable does not occur in any payload passed here. -/
def shift (t : Term) : Term := abstractTerm 9999 0 t

def normalizeTo (Γ : List Ty) (desired original : Formula) (proof : P) : Option P := do
  let normalized ← NativeJointNormalizationInference.normalizedFormula Γ 2 48 original
  return .impElim normalized
    (.rule (.inl (.inr (.inl (.restoreFormula 2 48 desired)))))
    (.impElim original
      (.rule (.inl (.inr (.inl (.normalizeFormula 2 48 original))))) proof)

/-- Instantiate the actual closed finite certificate. With `moved=true`, fuse
the mapped sum to the literal all-presentation expression as a second step. -/
def rowIdentity (Γ : List Ty) (face s mu rows z : Term) (moved : Bool) : Option (Formula × P) := do
  let a := q00 s mu
  let b := q01 s mu
  let c := q10 s mu
  let d := q11 s mu
  let (claim, proof) ← specialize Γ NativeJointFiniteAdjointCertificate.sentence
    [face,a,b,c,d,z,rows] NativeJointFiniteAdjointCertificate.certificate
  let .eq mapped pulled := claim | none
  if !moved then return (.eq pulled mapped, .eqSymm proof)
  let mapBody := abstractTerm 96 0
    (NativeJointFiniteAdjointCertificate.mappedRow a b c d (.free 96))
  let weightBody := abstractTerm 96 0
    (NativeJointFiniteAdjointCertificate.weighted face z (.free 96))
  let code := NativeJointFiniteInference.RuleCode.sumMap rowTy rows mapBody weightBody
  let inferred ← NativeJointFiniteInference.inferRule Γ [] code
  let .eq _ fused := eraseFormula inferred | none
  return (.eq pulled fused, .eqTrans mapped (.eqSymm proof) (.rule (.inr code)))

/-- A function equality obtained from the pointwise row identity. Both sides
retain their actual lambda/pair/beta syntax; normalization is independently
checked by generic rules after the finite identity has been proved. -/
def presentedPullback (Γ : List Ty) (face s mu rows : Term) (moved : Bool) : Option (Formula × P) := do
  let left := pullbackSection s mu (rowsSection face rows)
  let right := if moved then movedRowsSection face (direction s) mu rows
    else rowsSection face (mapRows s mu rows)
  let desired := Formula.eq (.app (shift left) (.bound 0)) (.app (shift right) (.bound 0))
  let (identity, proof) ← rowIdentity (pointTy :: Γ) (shift face) (shift s)
    (shift mu) (shift rows) (.bound 0) moved
  return (.eq left right, .funExt (← normalizeTo (pointTy :: Γ) desired identity proof))

/-- Use the actual input presentation hypothesis via ordinary equality
substitution. No rule is allowed to assume that a section has a presentation. -/
def presentationProof (Γ : List Ty) (face s mu i rows : Term) (moved : Bool)
    (presentation : P) : Option (Formula × P) := do
  let (base, proof) ← presentedPullback Γ face s mu rows moved
  let .eq _ right := base | none
  let template := abstractFormula 999 0
    (.eq (pullbackSection s mu (.free 999)) right)
  return (.eq (pullbackSection s mu (content s i)) right,
    .eqSubst sectionTy template (rowsSection face rows) (content s i)
      (.eqSymm presentation) proof)

/-- Context [rows,index,companion,state,face], hypotheses
[presentation,companion,admission,generation]. -/
def generatedWithRows : Option P := do
  let Γ := [.list rowTy,.index,pointTy,stateTy,.boolean]
  let rows := Term.bound 0
  let i := Term.bound 1
  let mu := Term.bound 2
  let s := Term.bound 3
  let face := Term.bound 4
  let witness := mapRows s mu rows
  let desired := Formula.eq (content (.snd (outputWitness s mu)) i) (rowsSection face witness)
  let (claim, proof) ← presentationProof Γ face s mu i rows false (.hyp 0)
  return .exIntro witness (← normalizeTo Γ desired claim proof)

/-- The input presentation existential is eliminated separately at each index,
including an empty Index; no global choice of presentations is made. -/
def generatedAtIndex : Option P := do
  let Γ := [.index,pointTy,stateTy,.boolean]
  let (claim, proof) ← specialize Γ (generated (.bound 3) (.bound 2)) [.bound 0] (.hyp 2)
  let .ex a body := claim | none
  return .exElim a body proof (← generatedWithRows)

/-- Context [rows,index,companion,state,face], hypotheses
[presentation,companion,admission,generation]. -/
def allPresentations : Option P := do
  let Γ := [.list rowTy,.index,pointTy,stateTy,.boolean]
  let rows := Term.bound 0
  let i := Term.bound 1
  let mu := Term.bound 2
  let s := Term.bound 3
  let face := Term.bound 4
  let desired := Formula.eq (content (.snd (outputWitness s mu)) i)
    (movedRowsSection face (direction s) mu rows)
  let (claim, proof) ← presentationProof Γ face s mu i rows true (.hyp 0)
  normalizeTo Γ desired claim proof

def computationalEquality (Γ : List Ty) (goal : Formula) : Option P := do
  let .eq _ right := goal | none
  normalizeTo Γ goal (.eq right right) .eqRefl

def fields : Option P := do
  let Γ := [pointTy,stateTy,.boolean]
  let goal := outputFields (.bound 2) (.bound 1) (outputWitness (.bound 1) (.bound 0)) (.bound 0)
  let .conj f0 (.conj f1 (.conj f2 (.conj f3 _))) := goal | none
  return .conjIntro (← computationalEquality Γ f0)
    (.conjIntro (← computationalEquality Γ f1)
      (.conjIntro (← computationalEquality Γ f2)
        (.conjIntro (← computationalEquality Γ f3)
          (.allIntro (.allIntro (.impIntro (← allPresentations)))))))

def body : Option P := do
  return .conjIntro (.allIntro (← generatedAtIndex))
    (.conjIntro (.hyp 1) (.exIntro (.bound 0) (.conjIntro (.hyp 0) (← fields))))

def certificate : P :=
  .allIntro (.allIntro (.allIntro (.impIntro (.impIntro (.impIntro (body.getD .truth))))))

theorem builder_succeeded : body.isSome = true := by decide
theorem sentence_well_formed : wellFormed [] sentence = true := by decide
theorem accepted : check NativeJointFiniteAdjointCertificate.inferRule certificate sentence = true := by decide

end Concise.NativeJointOutputExistenceCertificate

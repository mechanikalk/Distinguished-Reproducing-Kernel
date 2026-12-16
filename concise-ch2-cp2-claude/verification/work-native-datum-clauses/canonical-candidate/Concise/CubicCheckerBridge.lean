import Concise.CubicCheckerCore
import Concise.CubicSolution

/-!
# The core cubic checker inside the existing solution

The finite core language embeds into the unchanged arithmetic syntax and
TraceProof calculus. Translation preserves term values, formula meanings and
the exact inferred conclusion. For the cubic computation it gives precisely
the previously stored formula and proof tree, including their closing unit.

Acceptance below is obtained from the core checker's concrete certificate,
not from the inherited certificate-acceptance theorem or semantic completeness.
The resulting proof member uses the existing geometric existence theorem.
Only the separate core checker is subject to an empty-axiom audit: this bridge
retains the inherited foundation of native arithmetic and complex geometry.
-/

namespace Concise.CubicCheckerBridge

open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open CompactCubicCore SolutionMembership

/-- Embed the closed literal/addition terms without changing their syntax. -/
def term : CubicCheckerCore.Term → ATerm
  | .lit n => .lit n
  | .plus a b => .plus (term a) (term b)

/-- The same finite equality/conjunction formula in the inherited language. -/
def sentence : CubicCheckerCore.Formula → NFormula
  | .equal a b => .equal (term a) (term b)
  | .conj a b => .conj (sentence a) (sentence b)

/-- Each core inference rule is an existing rule of the unchanged checker. -/
def proof : CubicCheckerCore.Proof → TraceProof
  | .refl a => .base (.eq (.refl (term a)))
  | .closed a b => .base (.eq (.closed (term a, term b)))
  | .conj p q => .conj (proof p) (proof q)

theorem term_value (ρ : Nat → Nat) (a : CubicCheckerCore.Term) :
    evalNumber ρ (term a) = CubicCheckerCore.evalTerm a := by
  induction a with
  | lit n => rfl
  | plus a b ha hb => simp only [term, evalNumber, CubicCheckerCore.evalTerm, ha, hb]

theorem term_closedValue (a : CubicCheckerCore.Term) :
    closedValue (term a) = some (CubicCheckerCore.evalTerm a) := by
  induction a with
  | lit n => rfl
  | plus a b ha hb => simp [term, closedValue, CubicCheckerCore.evalTerm, ha, hb]

theorem term_injective : Function.Injective term := by
  intro source target h
  induction source generalizing target with
  | lit n =>
    cases target with
    | lit m => exact congrArg CubicCheckerCore.Term.lit (ATerm.lit.inj h)
    | plus a b => cases h
  | plus a b ha hb =>
    cases target with
    | lit n => cases h
    | plus c d =>
      have parts := ATerm.plus.inj h
      exact congrArg₂ CubicCheckerCore.Term.plus (ha parts.1) (hb parts.2)

theorem sentence_injective : Function.Injective sentence := by
  intro source target h
  induction source generalizing target with
  | equal a b =>
    cases target with
    | equal c d =>
      have parts := NFormula.equal.inj h
      exact congrArg₂ CubicCheckerCore.Formula.equal
        (term_injective parts.1) (term_injective parts.2)
    | conj c d => cases h
  | conj a b ha hb =>
    cases target with
    | equal c d => cases h
    | conj c d =>
      have parts := NFormula.conj.inj h
      exact congrArg₂ CubicCheckerCore.Formula.conj (ha parts.1) (hb parts.2)

theorem sentence_meaning (ρ : Nat → Nat) (φ : CubicCheckerCore.Formula) :
    numberFormula ρ (sentence φ) ↔ CubicCheckerCore.Holds φ := by
  induction φ with
  | equal a b => simp only [sentence, numberFormula, term_value, CubicCheckerCore.Holds]
  | conj a b ha hb => simp only [sentence, numberFormula, CubicCheckerCore.Holds, ha, hb]

theorem closed_check (a b : CubicCheckerCore.Term) :
    checkClosed (term a, term b) = CubicCheckerCore.checkClosed a b := by
  simp [checkClosed, term_closedValue, CubicCheckerCore.checkClosed, Bool.beq_eq_decide_eq]

/-- Exact inference compatibility includes rejected proof trees. -/
theorem infer_compatibility (p : CubicCheckerCore.Proof) :
    inferTraceProof (proof p) = (CubicCheckerCore.infer p).map sentence := by
  induction p with
  | refl a => simp [proof, inferTraceProof, inferNProof, inferAProof, CubicCheckerCore.infer, sentence]
  | closed a b =>
    cases h : CubicCheckerCore.checkClosed a b <;>
      simp [proof, inferTraceProof, inferNProof, inferAProof,
        CubicCheckerCore.infer, closed_check, h, sentence]
  | conj p q hp hq =>
    simp only [proof, inferTraceProof, CubicCheckerCore.infer, hp, hq]
    cases CubicCheckerCore.infer p <;> cases CubicCheckerCore.infer q <;>
      simp [sentence]

/-- Acceptance is equivalent in both calculi for every translated pair. -/
theorem check_compatibility (p : CubicCheckerCore.Proof) (φ : CubicCheckerCore.Formula) :
    checkTraceProof (proof p) (sentence φ) = true ↔ CubicCheckerCore.check p φ = true := by
  rw [checkTraceProof_iff]
  simp only [CubicCheckerCore.check, decide_eq_true_eq, infer_compatibility]
  cases CubicCheckerCore.infer p <;> simp [sentence_injective.eq_iff]

theorem countTerm_translation (e : Exponent) (p : Polynomial) :
    term (CubicCheckerCore.countTerm e p) = CubicCertificate.countTerm e p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [CubicCheckerCore.countTerm, CubicCertificate.countTerm, term, ih]

theorem coefficientFormulas_translation (es : List Exponent) :
    sentence (CubicCheckerCore.coefficientFormulas es) = CubicCertificate.coefficientFormulas es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [CubicCheckerCore.coefficientFormulas, CubicCheckerCore.coefficientFormula,
      CubicCertificate.coefficientFormulas, CubicCertificate.coefficientEquation,
      sentence, term, countTerm_translation, ih,
      CubicCheckerCore.claimedCoefficient, CubicCertificate.claimedCoefficient]

theorem coefficientCertificates_translation (es : List Exponent) :
    proof (CubicCheckerCore.coefficientCertificates es) = CubicCertificate.coefficientCertificates es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [CubicCheckerCore.coefficientCertificates, CubicCertificate.coefficientCertificates,
      CubicCertificate.coefficientEquation, proof, term, countTerm_translation, ih,
      CubicCheckerCore.claimedCoefficient, CubicCertificate.claimedCoefficient]

theorem formula_translation : sentence CubicCheckerCore.formula = CubicCertificate.formula :=
  coefficientFormulas_translation candidates

theorem certificate_translation : proof CubicCheckerCore.certificate = CubicCertificate.certificate :=
  coefficientCertificates_translation candidates

/-- The existing explicit certificate is accepted because the core checker
accepts its exact translated source, without a supplied truth premise. -/
theorem certificate_accepted_from_core :
    checkTraceProof CubicCertificate.certificate CubicCertificate.formula = true := by
  rw [← certificate_translation, ← formula_translation]
  exact (check_compatibility _ _).2 CubicCheckerCore.certificate_accepted

/-- The original numerical encoding and decoder accept that same tree. -/
theorem certificateCode_accepted_from_core :
    checkTraceProofCode CubicCertificate.certificateCode (encodeNFormula CubicCertificate.formula) = true :=
  (ConstructiveWitness.legacy_accepts_encoded CubicCertificate.certificate CubicCertificate.formula).2
    ((checkTraceProof_iff _ _).1 certificate_accepted_from_core)

/-- Concrete source admission is constructed by the existing model. The core
certificate supplies the proof premise; no source or truth is assumed here. -/
theorem solution_member_from_core (compact : Bool) (ρ : Nat → Nat) :
    ∃ s : (datum compact).State,
      ProofMember s ρ CubicCertificate.certificateCode CubicCertificate.formula := by
  obtain ⟨s, hs⟩ := (datum compact).nonempty
  exact ⟨s, (proofMember_iff s ρ _ _).2 ⟨hs, certificateCode_accepted_from_core⟩⟩

/-- The zero-axiom core certificate, translated to the existing checker,
entails the maintained signed kernel formula. The complex interpretation is
still the separately audited geometric bridge. -/
theorem signed_kernel_from_core (compact : Bool) (z w : Fin 2 → ℂ) :
    Drk.FPL.KernelJetCarrier.kernel compact 3 z w =
      if compact then KernelFromCore.tableValue (z 0 * star (w 0)) (z 1 * star (w 1))
      else (KernelFromCore.tableValue (-(z 0 * star (w 0))) (-(z 1 * star (w 1))))⁻¹ := by
  cases compact
  · exact CubicSolution.noncompact_kernel_of_accepted z w CubicCertificate.certificateCode
      certificateCode_accepted_from_core
  · exact CubicSolution.compact_kernel_of_accepted z w CubicCertificate.certificateCode
      certificateCode_accepted_from_core

end Concise.CubicCheckerBridge

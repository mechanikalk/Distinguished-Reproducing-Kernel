import Concise.ProductCertificateCore
import Concise.CubicCheckerBridge
import Concise.ProjectiveInterpretation

/-!
# Internally certified factor permutations and projective cancellation

Finite count certificates are translated to the unchanged TraceProof calculus.
Any accepted code for the exact translated formula yields the claimed product
identity through checker soundness, formula semantics, and the interpretation
of words. The concrete projective numerator and denominator use certificates
whose acceptance is calculated in the core, without a supplied truth premise.

Only finite factor arithmetic is internally certified. Its semantics now uses
the genuine quotient of projective number-line representatives and its lifted
incidence multiplication, with every interpretation law proved. Complex values
are recovered by the quotient readout. Cancellation now uses its constructed
incidence division; nonzero scales and legal denominators remain explicit.
Existence and history of the proof packet use the constructed signed solution.
-/

namespace Concise.ProductSolution

open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open PolynomialSemanticsCore SolutionMembership

/-- The inherited sentence records exactly the core's count-equality formula. -/
def formula (p q : ProductCertificateCore.Word) : NFormula :=
  CubicCheckerBridge.sentence (ProductCertificateCore.formulaFor p q)

/-- Structurally encode the translated tree, preserving its exact original code. -/
def code (p : CubicCheckerCore.Proof) : Nat :=
  ConstructiveEncoders.encodeTraceProof (CubicCheckerBridge.proof p)

theorem code_eq_legacy (p : CubicCheckerCore.Proof) :
    code p = encodeTraceProof (CubicCheckerBridge.proof p) :=
  ConstructiveEncoders.encodeTraceProof_eq _

theorem code_accepted (p : CubicCheckerCore.Proof) (φ : CubicCheckerCore.Formula)
    (h : CubicCheckerCore.check p φ = true) :
    checkTraceProofCode (code p) (encodeNFormula (CubicCheckerBridge.sentence φ)) = true :=
  (ConstructiveWitness.legacy_accepts_encoded _ _).2
    ((checkTraceProof_iff _ _).1 ((CubicCheckerBridge.check_compatibility p φ).2 h))

/-- The interpreted equality follows from any accepted code for this exact
formula; no independent product-equality theorem is used. -/
theorem product_of_accepted {α : Type u} (I : Interpretation α) (values : Nat → α)
    (p q : ProductCertificateCore.Word) (certificate : Nat)
    (h : checkTraceProofCode certificate (encodeNFormula (formula p q)) = true) :
    ProductCertificateCore.evaluate I values p = ProductCertificateCore.evaluate I values q := by
  have truth := ConstructiveCertifiedSoundness.legacy_checked_sound certificate (formula p q) h (fun _ => 0)
  have coreTruth := (CubicCheckerBridge.sentence_meaning (fun _ => 0)
    (ProductCertificateCore.formulaFor p q)).1 truth
  exact ProductCertificateCore.product_of_formula I values p q coreTruth

/-- The two arithmetic claims are retained in one actual stored sentence. -/
def jointCoreFormula : CubicCheckerCore.Formula :=
  .conj (ProductCertificateCore.formulaFor ProductCertificateCore.numerator ProductCertificateCore.collected)
    (ProductCertificateCore.formulaFor ProductCertificateCore.denominator ProductCertificateCore.collected)

def jointCoreCertificate : CubicCheckerCore.Proof :=
  .conj ProductCertificateCore.numeratorCertificate ProductCertificateCore.denominatorCertificate

def jointFormula : NFormula := CubicCheckerBridge.sentence jointCoreFormula
def jointCode : Nat := code jointCoreCertificate

/-- Both component proofs are actually checked, then joined by the existing
conjunction rule. No semantic truth or acceptance assumption is supplied. -/
theorem jointCore_accepted : CubicCheckerCore.check jointCoreCertificate jointCoreFormula = true :=
  CubicCheckerCore.check_of_infer _ _
    (CubicCheckerCore.infer_conj_of_infers
      (of_decide_eq_true ProductCertificateCore.numerator_accepted)
      (of_decide_eq_true ProductCertificateCore.denominator_accepted))

theorem jointCode_accepted : checkTraceProofCode jointCode (encodeNFormula jointFormula) = true :=
  code_accepted jointCoreCertificate jointCoreFormula jointCore_accepted

/-- Soundness recovers both exact finite formulas from any accepted joint code. -/
theorem joint_formulas_of_accepted (certificate : Nat)
    (h : checkTraceProofCode certificate (encodeNFormula jointFormula) = true) :
    CubicCheckerCore.Holds
        (ProductCertificateCore.formulaFor ProductCertificateCore.numerator ProductCertificateCore.collected) ∧
      CubicCheckerCore.Holds
        (ProductCertificateCore.formulaFor ProductCertificateCore.denominator ProductCertificateCore.collected) :=
  (CubicCheckerBridge.sentence_meaning (fun _ => 0) jointCoreFormula).1
    (ConstructiveCertifiedSoundness.legacy_checked_sound certificate jointFormula h (fun _ => 0))

/-- Four independent scale factors and two independent scalar entries. -/
def sixValues (a b c d x y : ℂ) : Nat → ℂ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => x
  | 5 => y
  | _ => 0

/-- The exact formula is interpreted in the quotient's incidence arithmetic,
then read out in ℂ. Reassociation exposes the two pairings and common scale. -/
theorem numerator_factorization (a b c d x y : ℂ)
    (h : CubicCheckerCore.Holds
      (ProductCertificateCore.formulaFor ProductCertificateCore.numerator ProductCertificateCore.collected)) :
    (a * c * x) * (b * d * y) = ((a * c) * (b * d)) * (x * y) := by
  have hp := ProjectiveInterpretation.complex_product_of_formula
    (sixValues a b c d x y) ProductCertificateCore.numerator ProductCertificateCore.collected h
  simpa only [ProductCertificateCore.evaluate, ProductCertificateCore.numerator,
    ProductCertificateCore.collected, sixValues, KernelFromCore.complexInterpretation,
    mul_one, mul_assoc] using hp

/-- The denominator permutation collects precisely the same scale product. -/
theorem denominator_factorization (a b c d u v : ℂ)
    (h : CubicCheckerCore.Holds
      (ProductCertificateCore.formulaFor ProductCertificateCore.denominator ProductCertificateCore.collected)) :
    (a * d * u) * (b * c * v) = ((a * c) * (b * d)) * (u * v) := by
  have hp := ProjectiveInterpretation.complex_product_of_formula
    (sixValues a b c d u v) ProductCertificateCore.denominator ProductCertificateCore.collected h
  simpa only [ProductCertificateCore.evaluate, ProductCertificateCore.denominator,
    ProductCertificateCore.collected, sixValues, KernelFromCore.complexInterpretation,
    mul_one, mul_assoc] using hp

/-- Any accepted joint certificate supplies the factorizations. Nonzero scales
and the denominator then justify cancellation through constructed quotient division. -/
theorem projective_cancellation_of_accepted (certificate : Nat)
    (h : checkTraceProofCode certificate (encodeNFormula jointFormula) = true)
    (a b c d x y u v : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (huv : u * v ≠ 0) :
    (a * d * u) * (b * c * v) ≠ 0 ∧
      ((a * c * x) * (b * d * y)) / ((a * d * u) * (b * c * v)) = (x * y) / (u * v) := by
  obtain ⟨hn, hden⟩ := joint_formulas_of_accepted certificate h
  have hnum := numerator_factorization a b c d x y hn
  have hdenom := denominator_factorization a b c d u v hden
  have hscale : (a * c) * (b * d) ≠ 0 := mul_ne_zero (mul_ne_zero ha hc) (mul_ne_zero hb hd)
  constructor
  · rw [hdenom]
    exact mul_ne_zero hscale huv
  · rw [hnum, hdenom]
    exact ProjectiveInterpretation.complex_division_common_factor_cancel
      ((a * c) * (b * d)) (x * y) (u * v) hscale huv

/-- The concrete certificates discharge every arithmetic proof premise.
Only the exact projective domain conditions remain as hypotheses. -/
theorem projective_cancellation (a b c d x y u v : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (huv : u * v ≠ 0) :
    (a * d * u) * (b * c * v) ≠ 0 ∧
      ((a * c * x) * (b * d * y)) / ((a * d * u) * (b * c * v)) = (x * y) / (u * v) :=
  projective_cancellation_of_accepted jointCode jointCode_accepted a b c d x y u v ha hb hc hd huv

/-- Both factor claims inhabit one packet of the constructed signed solution.
The existing construction supplies its source admission, rather than assuming it. -/
theorem solution_member (compact : Bool) (ρ : Nat → Nat) :
    ∃ s : (datum compact).State, ProofMember s ρ jointCode jointFormula := by
  obtain ⟨s, hs⟩ := (datum compact).nonempty
  exact ⟨s, (proofMember_iff s ρ jointCode jointFormula).2 ⟨hs, jointCode_accepted⟩⟩

/-- The single packet carries both actual factor proofs through a complete
history of the same geometric rule, retaining source, codes and all registers. -/
theorem solution_member_history (compact : Bool) (ρ : Nat → Nat) :
    ∃ s : (datum compact).State,
      ProofMember s ρ jointCode jointFormula ∧
      Geometry.History (traceCertificatePacket s ρ jointCode jointFormula)
        ((fun n => (executionDatum compact).orbit n (traceCertificatePacket s ρ jointCode jointFormula)),
          fun _ => (Geometry.solution (Nat ⊕ Nat)).val.1 compact) ∧
      ∀ n,
        sourceView ((executionDatum compact).orbit n (traceCertificatePacket s ρ jointCode jointFormula)) =
          (datum compact).orbit n s ∧
        ((executionDatum compact).orbit n (traceCertificatePacket s ρ jointCode jointFormula)).content
          (.inr 0) = naturalSection compact (encodeNFormula jointFormula) ∧
        ((executionDatum compact).orbit n (traceCertificatePacket s ρ jointCode jointFormula)).content
          (.inr 1) = naturalSection compact jointCode ∧
        ∀ j, ((executionDatum compact).orbit n (traceCertificatePacket s ρ jointCode jointFormula)).content
          (.inr (j + 2)) = naturalSection compact (ρ j) := by
  obtain ⟨s, hs⟩ := solution_member compact ρ
  refine ⟨s, hs, MemberGeometry.packet_history hs, ?_⟩
  intro n
  have history := proofMember_history hs n
  exact ⟨history.1, history.2.2.2⟩

end Concise.ProductSolution

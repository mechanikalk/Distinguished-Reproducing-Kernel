import Concise.ProjectorCertificateCoreDraft
import Concise.TraceProjectors
import Concise.ProductSolution
import Concise.CarriedInterpretation

/-!
Any accepted native code for the exact finite factor-count sentence yields an
actual outer-product matrix multiplication identity. Each summand is rewritten
using the formula's interpreted reordering; only entry expansion, reassociation
and finite-sum distributivity finish the proof. Existing rank-one multiplication
lemmas are not used. Signed rank-one/projector specialization then uses the
actual dualRow and normalization. Only factor arithmetic is internally encoded;
matrix summation, Hermitian pairing and nonnull field normalization remain
external semantic proofs in the existing complex/module model.
-/

noncomputable section
namespace Concise.ProjectorCertificateSemanticsDraft
open HermitianCycles
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open scoped Matrix BigOperators

abbrev coreFormula := ProjectorCertificateCoreDraft.formula

def formula : NFormula := ProductSolution.formula
  ProjectorCertificateCoreDraft.inputFactors ProjectorCertificateCoreDraft.outputFactors

def code : Nat := ProductSolution.code ProjectorCertificateCoreDraft.certificate

theorem code_accepted : checkTraceProofCode code (encodeNFormula formula) = true :=
  ProductSolution.code_accepted ProjectorCertificateCoreDraft.certificate coreFormula
    ProjectorCertificateCoreDraft.accepted

/-- Generic native soundness, with no decoding into the chosen smaller proof. -/
theorem formula_of_accepted (certificate : Nat)
    (h : checkTraceProofCode certificate (encodeNFormula formula) = true) :
    CubicCheckerCore.Holds coreFormula :=
  (CubicCheckerBridge.sentence_meaning (fun _ => 0) coreFormula).1
    (checkTraceProofCode_sound_number certificate formula h (fun _ => 0))

def fourValues (a b c d : ℂ) : Nat → ℂ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => 0

/-- The certificate supplies precisely the summand reordering. -/
theorem factor_of_formula (h : CubicCheckerCore.Holds coreFormula) (a b c d : ℂ) :
    (a * b) * (c * d) = (b * c) * (a * d) := by
  have hp := ProjectiveInterpretation.complex_product_of_formula (fourValues a b c d)
    ProjectorCertificateCoreDraft.inputFactors ProjectorCertificateCoreDraft.outputFactors h
  simpa only [ProductCertificateCore.evaluate, ProjectorCertificateCoreDraft.inputFactors,
    ProjectorCertificateCoreDraft.outputFactors, fourValues,
    KernelFromCore.complexInterpretation, mul_one, mul_assoc] using hp

/-- The same finite truth interpreted in one actual admitted state frame. -/
theorem factor_in_state {compact : Bool} {Index : Type*}
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s)
    (h : CubicCheckerCore.Holds coreFormula) (a b c d : ℂ) :
    (a * b) * (c * d) = (b * c) * (a * d) := by
  have hp := CarriedInterpretation.complex_product_of_formula s hs (fourValues a b c d)
    ProjectorCertificateCoreDraft.inputFactors ProjectorCertificateCoreDraft.outputFactors h
  simpa only [ProductCertificateCore.evaluate, ProjectorCertificateCoreDraft.inputFactors,
    ProjectorCertificateCoreDraft.outputFactors, fourValues,
    KernelFromCore.complexInterpretation, mul_one, mul_assoc] using hp

/-- Entry-by-entry semantics. The factor premise is discharged by certificate
soundness in the endpoints below, not by an independent matrix-product theorem. -/
theorem outer_product_from_factors
    (hf : ∀ a b c d : ℂ, (a * b) * (c * d) = (b * c) * (a * d))
    (z r u v : Homogeneous) :
    Matrix.vecMulVec z r * Matrix.vecMulVec u v = (r ⬝ᵥ u) • Matrix.vecMulVec z v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  exact hf (z i) (r k) (u k) (v j)

theorem outer_product_of_formula (h : CubicCheckerCore.Holds coreFormula)
    (z r u v : Homogeneous) :
    Matrix.vecMulVec z r * Matrix.vecMulVec u v = (r ⬝ᵥ u) • Matrix.vecMulVec z v :=
  outer_product_from_factors (factor_of_formula h) z r u v

theorem outer_product_of_accepted (certificate : Nat)
    (h : checkTraceProofCode certificate (encodeNFormula formula) = true)
    (z r u v : Homogeneous) :
    Matrix.vecMulVec z r * Matrix.vecMulVec u v = (r ⬝ᵥ u) • Matrix.vecMulVec z v :=
  outer_product_of_formula (formula_of_accepted certificate h) z r u v

theorem rankOne_from_factors
    (hf : ∀ a b c d : ℂ, (a * b) * (c * d) = (b * c) * (a * d))
    (compact : Bool) (z w u v : Homogeneous) :
    TraceProjectors.rankOne compact z w * TraceProjectors.rankOne compact u v =
      signedHermitian compact u w • TraceProjectors.rankOne compact z v := by
  simpa only [TraceProjectors.rankOne, TraceProjectors.dualRow_dot] using
    outer_product_from_factors hf z (TraceProjectors.dualRow compact w)
      u (TraceProjectors.dualRow compact v)

theorem rankOne_of_accepted (certificate : Nat)
    (h : checkTraceProofCode certificate (encodeNFormula formula) = true)
    (compact : Bool) (z w u v : Homogeneous) :
    TraceProjectors.rankOne compact z w * TraceProjectors.rankOne compact u v =
      signedHermitian compact u w • TraceProjectors.rankOne compact z v :=
  rankOne_from_factors (factor_of_formula (formula_of_accepted certificate h)) compact z w u v

theorem projector_product_from_factors
    (hf : ∀ a b c d : ℂ, (a * b) * (c * d) = (b * c) * (a * d))
    (compact : Bool) (z w : Homogeneous) :
    TraceProjectors.projector compact z * TraceProjectors.projector compact w =
      (signedHermitian compact w z /
        (signedHermitian compact z z * signedHermitian compact w w)) •
        TraceProjectors.rankOne compact z w := by
  rw [TraceProjectors.projector, TraceProjectors.projector, Matrix.smul_mul,
    Matrix.mul_smul, rankOne_from_factors hf, smul_smul, smul_smul]
  congr 1
  ring

theorem projector_idempotent_from_factors
    (hf : ∀ a b c d : ℂ, (a * b) * (c * d) = (b * c) * (a * d))
    (compact : Bool) (z : Homogeneous) (hz : signedHermitian compact z z ≠ 0) :
    TraceProjectors.projector compact z * TraceProjectors.projector compact z =
      TraceProjectors.projector compact z := by
  rw [projector_product_from_factors hf, TraceProjectors.projector]
  congr 1
  field_simp

theorem projector_idempotent_of_accepted (certificate : Nat)
    (h : checkTraceProofCode certificate (encodeNFormula formula) = true)
    (compact : Bool) (z : Homogeneous) (hz : signedHermitian compact z z ≠ 0) :
    TraceProjectors.projector compact z * TraceProjectors.projector compact z =
      TraceProjectors.projector compact z :=
  projector_idempotent_from_factors
    (factor_of_formula (formula_of_accepted certificate h)) compact z hz

end Concise.ProjectorCertificateSemanticsDraft

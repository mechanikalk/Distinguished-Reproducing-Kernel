import Concise.GramTriangle
import Concise.FourFamilySelection
import Mathlib.LinearAlgebra.Determinant

/-! Exact realizable triangle examples, not arbitrary Hermitian packets.
Both faces have identical pair moduli and different normalized determinants.
This proves non-determination in general, not freedom of phase for EVERY
prescribed triple of pair moduli (which would be a stronger assertion).
-/
noncomputable section
namespace Concise.TrianglePhaseExamplesDraft
open Matrix HermitianCycles GramTriangle

def first (compact : Bool) : Fin 3 → Homogeneous :=
  if compact then ![![1,0,0], ![1,1,0], ![1,0,1]]
  else ![![1,0,0], ![1,1/2,0], ![1,0,1/2]]

def second (compact : Bool) : Fin 3 → Homogeneous :=
  if compact then ![![1,0,0], ![1,1,0], ![1,(-2+4*Complex.I)/5,(1+2*Complex.I)/5]]
  else ![![1,0,0], ![1,1/2,0], ![1,(4+32*Complex.I)/65,(1+8*Complex.I)/130]]

def firstGram (compact : Bool) : Matrix (Fin 3) (Fin 3) ℂ :=
  if compact then ![![1,1,1], ![1,2,1], ![1,1,2]]
  else ![![1,1,1], ![1,3/4,1], ![1,1,3/4]]

def secondGram (compact : Bool) : Matrix (Fin 3) (Fin 3) ℂ :=
  if compact then ![![1,1,1], ![1,2,(3-4*Complex.I)/5], ![1,(3+4*Complex.I)/5,2]]
  else ![![1,1,1], ![1,3/4,(63+16*Complex.I)/65], ![1,(63-16*Complex.I)/65,3/4]]

theorem first_gram (compact : Bool) : gramMatrix compact (first compact) = firstGram compact := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases compact <;>
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, gramMatrix, first, firstGram, signedHermitian]

theorem second_gram (compact : Bool) : gramMatrix compact (second compact) = secondGram compact := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases compact <;>
    apply Complex.ext <;>
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, gramMatrix, second, secondGram, signedHermitian, Complex.div_re,
      Complex.div_im, Complex.normSq, Complex.mul_re, Complex.mul_im]

def pairPacket (compact : Bool) (x : Fin 3 → Homogeneous) : Fin 3 → ℂ :=
  ![pairEta compact (x 0) (x 1), pairEta compact (x 1) (x 2),
    pairEta compact (x 2) (x 0)]

theorem pairPacket_from_gram (compact : Bool) (x : Fin 3 → Homogeneous) :
    pairPacket compact x =
      ![(Complex.normSq (gramMatrix compact x 0 1) : ℂ) /
          (gramMatrix compact x 0 0 * gramMatrix compact x 1 1),
        (Complex.normSq (gramMatrix compact x 1 2) : ℂ) /
          (gramMatrix compact x 1 1 * gramMatrix compact x 2 2),
        (Complex.normSq (gramMatrix compact x 2 0) : ℂ) /
          (gramMatrix compact x 2 2 * gramMatrix compact x 0 0)] := rfl

theorem same_pair_moduli (compact : Bool) :
    pairPacket compact (first compact) = pairPacket compact (second compact) := by
  rw [pairPacket_from_gram, pairPacket_from_gram, first_gram, second_gram]
  ext i
  fin_cases i <;> cases compact <;> apply Complex.ext <;>
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, firstGram, secondGram, Complex.div_re, Complex.div_im,
      Complex.normSq, Complex.mul_re, Complex.mul_im]

theorem normalizedDet_from_gram (compact : Bool) (x : Fin 3 → Homogeneous) :
    normalizedGramDeterminant compact x = Matrix.det (gramMatrix compact x) /
      (gramMatrix compact x 0 0 * gramMatrix compact x 1 1 * gramMatrix compact x 2 2) := rfl

theorem first_normalizedDet (compact : Bool) :
    normalizedGramDeterminant compact (first compact) =
      if compact then (1/4 : ℂ) else 1/9 := by
  rw [normalizedDet_from_gram, first_gram]
  cases compact <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, firstGram, Matrix.det_fin_three]

theorem second_normalizedDet (compact : Bool) :
    normalizedGramDeterminant compact (second compact) =
      if compact then (1/20 : ℂ) else 1/585 := by
  rw [normalizedDet_from_gram, second_gram]
  cases compact <;> apply Complex.ext <;>
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, secondGram, Matrix.det_fin_three, Complex.div_re, Complex.div_im,
      Complex.normSq, Complex.mul_re, Complex.mul_im]

theorem different_determinants (compact : Bool) :
    normalizedGramDeterminant compact (first compact) ≠
      normalizedGramDeterminant compact (second compact) := by
  rw [first_normalizedDet, second_normalizedDet]
  cases compact <;> norm_num

/-- The affine coordinates represented by an already normalized homogeneous vector. -/
def affineTail (x : Homogeneous) : Affine := ![x 1, x 2]

theorem first_affine_coordinate (compact : Bool) (i : Fin 3) : first compact i 0 = 1 := by
  fin_cases i <;> cases compact <;> rfl

theorem second_affine_coordinate (compact : Bool) (i : Fin 3) : second compact i 0 = 1 := by
  fin_cases i <;> cases compact <;> rfl

theorem affineTail_lift (x : Homogeneous) (hx : x 0 = 1) : affineLift (affineTail x) = x := by
  ext i
  fin_cases i <;> simp [affineLift, affineTail, hx, Matrix.cons_val_two]

theorem first_affine (compact : Bool) (i : Fin 3) :
    affineLift (affineTail (first compact i)) = first compact i :=
  affineTail_lift _ (first_affine_coordinate compact i)

theorem second_affine (compact : Bool) (i : Fin 3) :
    affineLift (affineTail (second compact i)) = second compact i :=
  affineTail_lift _ (second_affine_coordinate compact i)

/-- These are actual valid chart arguments; on the noncompact face the
inequality is the open unit-ball inequality, not just nonzero denominator. -/
theorem first_chart (compact : Bool) (i : Fin 3) :
    FourFamilySelection.ChartDomain compact (affineTail (first compact i)) := by
  cases compact <;> fin_cases i <;>
    norm_num [FourFamilySelection.ChartDomain, affineTail, first, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.normSq, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]

theorem second_chart (compact : Bool) (i : Fin 3) :
    FourFamilySelection.ChartDomain compact (affineTail (second compact i)) := by
  cases compact <;> fin_cases i <;>
    norm_num [FourFamilySelection.ChartDomain, affineTail, second, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Complex.normSq, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]

theorem first_domain (compact : Bool) :
    TriangleDomain compact (first compact 0) (first compact 1) (first compact 2) := by
  change gramMatrix compact (first compact) 0 0 ≠ 0 ∧
    gramMatrix compact (first compact) 1 1 ≠ 0 ∧ gramMatrix compact (first compact) 2 2 ≠ 0
  rw [first_gram]
  cases compact <;> norm_num [firstGram, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

theorem second_domain (compact : Bool) :
    TriangleDomain compact (second compact 0) (second compact 1) (second compact 2) := by
  change gramMatrix compact (second compact) 0 0 ≠ 0 ∧
    gramMatrix compact (second compact) 1 1 ≠ 0 ∧ gramMatrix compact (second compact) 2 2 ≠ 0
  rw [second_gram]
  cases compact <;> norm_num [secondGram, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

theorem first_independent (compact : Bool) : LinearIndependent ℂ (first compact) := by
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  intro hz
  have hre := congrArg Complex.re hz
  cases compact <;>
    norm_num [first, Matrix.det_fin_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Complex.div_re, Complex.div_im, Complex.normSq,
      Complex.mul_re, Complex.mul_im] at hre

theorem second_independent (compact : Bool) : LinearIndependent ℂ (second compact) := by
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  intro hz
  have hre := congrArg Complex.re hz
  cases compact <;>
    norm_num [second, Matrix.det_fin_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Complex.div_re, Complex.div_im, Complex.normSq,
      Complex.mul_re, Complex.mul_im] at hre

/-- A deliberately legal locus: affine chart points (inside the actual ball on
CH2), all non-null vertices, and independent homogeneous representatives. -/
def LegalTriangle (compact : Bool) (x : Fin 3 → Homogeneous) : Prop :=
  (∀ i, x i 0 = 1) ∧
  (∀ i, FourFamilySelection.ChartDomain compact (affineTail (x i))) ∧
  TriangleDomain compact (x 0) (x 1) (x 2) ∧ LinearIndependent ℂ x

theorem first_legal (compact : Bool) : LegalTriangle compact (first compact) :=
  ⟨first_affine_coordinate compact, first_chart compact, first_domain compact, first_independent compact⟩

theorem second_legal (compact : Bool) : LegalTriangle compact (second compact) :=
  ⟨second_affine_coordinate compact, second_chart compact, second_domain compact, second_independent compact⟩

/-- Exact realizable witnesses on each face, within the displayed legal locus. -/
theorem realizable_counterexamples (compact : Bool) :
    LegalTriangle compact (first compact) ∧ LegalTriangle compact (second compact) ∧
      pairPacket compact (first compact) = pairPacket compact (second compact) ∧
      normalizedGramDeterminant compact (first compact) ≠
        normalizedGramDeterminant compact (second compact) :=
  ⟨first_legal compact, second_legal compact, same_pair_moduli compact, different_determinants compact⟩

/-- Pair-modulus data do not determine the normalized determinant in general,
even on realizable independent chart triangles. This does not quantify over
every prescribed pair triple or claim phase freedom on every fiber. -/
theorem no_pair_modulus_rule (compact : Bool) :
    ¬ ∃ F : (Fin 3 → ℂ) → ℂ, ∀ x, LegalTriangle compact x →
      normalizedGramDeterminant compact x = F (pairPacket compact x) := by
  rintro ⟨F, hF⟩
  apply different_determinants compact
  rw [hF _ (first_legal compact), hF _ (second_legal compact), same_pair_moduli]

/-- The two legal triangles have different real cyclic terms, by the actual
Gram identity rather than by treating arbitrary Gram entries as realizable. -/
theorem different_real_omega (compact : Bool) :
    (omega compact (first compact 0) (first compact 1) (first compact 2)).re ≠
      (omega compact (second compact 0) (second compact 1) (second compact 2)).re := by
  intro he
  have hp := same_pair_moduli compact
  have h0 := congrFun hp 0
  have h1 := congrFun hp 1
  have h2 := congrFun hp 2
  change pairEta compact (first compact 0) (first compact 1) =
    pairEta compact (second compact 0) (second compact 1) at h0
  change pairEta compact (first compact 1) (first compact 2) =
    pairEta compact (second compact 1) (second compact 2) at h1
  change pairEta compact (first compact 2) (first compact 0) =
    pairEta compact (second compact 2) (second compact 0) at h2
  apply different_determinants compact
  rw [normalized_gram_identity_realPart compact (first compact) (first_domain compact),
    normalized_gram_identity_realPart compact (second compact) (second_domain compact), h0, h1, h2, he]

/-- Even allowing cyclic reversal (complex conjugation) does not identify
these cyclic products. This is not a separate theorem about an angle quotient. -/
theorem distinct_conjugation_orbits (compact : Bool) :
    omega compact (first compact 0) (first compact 1) (first compact 2) ≠
        omega compact (second compact 0) (second compact 1) (second compact 2) ∧
      omega compact (first compact 0) (first compact 1) (first compact 2) ≠
        star (omega compact (second compact 0) (second compact 1) (second compact 2)) := by
  constructor
  · intro h
    exact different_real_omega compact (congrArg Complex.re h)
  · intro h
    apply different_real_omega compact
    simpa using congrArg Complex.re h

end Concise.TrianglePhaseExamplesDraft

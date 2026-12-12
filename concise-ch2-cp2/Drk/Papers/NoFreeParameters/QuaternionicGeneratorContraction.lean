import Drk.Papers.NoFreeParameters.QuaternionicBoundaryObstruction
import Drk.Papers.NoFreeParameters.PrimitiveGeneratorContraction

/-!
The real metric contraction of the quaternionic boundary bracket with a
specified horizontal generator. The convention is beta(x,y)=Im(star x*y),
with no factor of two. The actual horizontal carrier here is one quaternion,
identified with the existing `Horizontal 1` by its sole coordinate.

The standard real orthonormal basis is 1,i,j,k. Left multiplication by any
quaternion has zero contraction; right multiplication by b has contraction
4 Im(b). In particular both unit-i generators square to minus the identity
and preserve the same real metric, but their contractions are different.
These are tests of the specified generated actions and a proposed primitive
readout, not full DRK solutions or counterexamples to the full datum.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicGeneratorContraction

open Quaternion QuaternionicBoundaryObstruction Module
open scoped BigOperators

local notation "ℍ" => Quaternion ℝ

-- Review role: SUPPORT | QuaternionicGeneratorContraction.iUnit
def iUnit : ℍ := ⟨0, 1, 0, 0⟩

-- Review role: SUPPORT | QuaternionicGeneratorContraction.jUnit
def jUnit : ℍ := ⟨0, 0, 1, 0⟩

-- Review role: SUPPORT | QuaternionicGeneratorContraction.kUnit
def kUnit : ℍ := ⟨0, 0, 0, 1⟩

-- Review role: SUPPORT | QuaternionicGeneratorContraction.basisVector
def basisVector : Fin 4 → ℍ := ![1, iUnit, jUnit, kUnit]

/-- The standard real basis; its Gram orthonormality is checked below. -/
-- Review role: SUPPORT | QuaternionicGeneratorContraction.quaternionBasis
def quaternionBasis : Basis (Fin 4) ℝ ℍ :=
  QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)

-- Review role: BRIDGE | QuaternionicGeneratorContraction.quaternionBasis_apply
theorem quaternionBasis_apply (a : Fin 4) : quaternionBasis a = basisVector a := by
  change ((Basis.ofEquivFun (QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)) :
    Basis (Fin 4) ℝ ℍ) : Fin 4 → ℍ) a = basisVector a
  rw [Basis.coe_ofEquivFun]
  change (⟨(Pi.single a 1 : Fin 4 → ℝ) 0, (Pi.single a 1 : Fin 4 → ℝ) 1,
    (Pi.single a 1 : Fin 4 → ℝ) 2, (Pi.single a 1 : Fin 4 → ℝ) 3⟩ : ℍ) = basisVector a
  fin_cases a <;> apply Quaternion.ext <;>
    norm_num [basisVector, iUnit, jUnit, kUnit, Pi.single_apply, Fin.ext_iff]

-- Review role: BRIDGE | QuaternionicGeneratorContraction.quaternionBasis_orthonormal
theorem quaternionBasis_orthonormal (a b : Fin 4) :
    horizontalGram (fun _ : Fin 1 => quaternionBasis a)
      (fun _ => quaternionBasis b) = if a = b then 1 else 0 := by
  rw [quaternionBasis_apply, quaternionBasis_apply]
  fin_cases a <;> fin_cases b <;>
    norm_num [horizontalGram, basisVector, iUnit, jUnit, kUnit]

/-- The bracket is the existing quaternionic boundary bracket, bundled bilinearly. -/
-- Review role: SUPPORT | QuaternionicGeneratorContraction.beta
def beta : ℍ →ₗ[ℝ] ℍ →ₗ[ℝ] Vertical where
  toFun x :=
    { toFun := fun y => bracket (fun _ : Fin 1 => x) (fun _ => y)
      map_add' y z := bracket_add_right _ _ _
      map_smul' c y := bracket_smul_right c _ _ }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    exact bracket_add_left _ _ _
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    exact bracket_smul_left c _ _

-- Review role: BRIDGE | QuaternionicGeneratorContraction.beta_apply
theorem beta_apply (x y : ℍ) : beta x y = imaginary (star x * y) := by
  simp [beta, bracket]

/-- Left multiplication, regarded only as a real linear action. -/
-- Review role: SUPPORT | QuaternionicGeneratorContraction.left
def left (b : ℍ) : ℍ →ₗ[ℝ] ℍ where
  toFun x := b * x
  map_add' x y := mul_add b x y
  map_smul' c x := mul_real_smul c b x

/-- Right multiplication is a different real linear action on the same carrier. -/
-- Review role: SUPPORT | QuaternionicGeneratorContraction.right
def right (b : ℍ) : ℍ →ₗ[ℝ] ℍ where
  toFun x := x * b
  map_add' x y := add_mul x y b
  map_smul' c x := real_smul_mul c x b

-- Review role: SUPPORT | QuaternionicGeneratorContraction.contraction
def contraction (Q : ℍ →ₗ[ℝ] ℍ) : Vertical :=
  ∑ a : Fin 4, beta (quaternionBasis a) (Q (quaternionBasis a))

/-- Imaginary components cancel in the full real metric contraction for left action. -/
-- Review role: MAIN | QuaternionicGeneratorContraction.contraction_left
theorem contraction_left (b : ℍ) : contraction (left b) = 0 := by
  funext k
  fin_cases k <;>
    norm_num [contraction, quaternionBasis_apply, basisVector, iUnit, jUnit, kUnit,
      beta_apply, left, imaginary, Fin.sum_univ_four, Matrix.cons_val_two,
      Matrix.cons_val_three]

/-- Right action supplies four identical imaginary contributions. -/
-- Review role: MAIN | QuaternionicGeneratorContraction.contraction_right
theorem contraction_right (b : ℍ) : contraction (right b) = (4 : ℝ) • imaginary b := by
  funext k
  fin_cases k <;>
    norm_num [contraction, quaternionBasis_apply, basisVector, iUnit, jUnit, kUnit,
      beta_apply, right, imaginary, Fin.sum_univ_four, Matrix.cons_val_two,
      Matrix.cons_val_three] <;> ring

-- Review role: SUPPORT | QuaternionicGeneratorContraction.iUnit_square
theorem iUnit_square : iUnit * iUnit = (-1 : ℍ) := by
  apply Quaternion.ext <;> norm_num [iUnit]

-- Review role: SUPPORT | QuaternionicGeneratorContraction.iUnit_normSq
theorem iUnit_normSq : normSq iUnit = 1 := by norm_num [iUnit, normSq_def']

-- Review role: DIAGNOSTIC | QuaternionicGeneratorContraction.left_i_square
theorem left_i_square : left iUnit * left iUnit = -LinearMap.id := by
  apply LinearMap.ext
  intro x
  change iUnit * (iUnit * x) = -x
  rw [← mul_assoc, iUnit_square]
  apply Quaternion.ext <;> norm_num

-- Review role: DIAGNOSTIC | QuaternionicGeneratorContraction.right_i_square
theorem right_i_square : right iUnit * right iUnit = -LinearMap.id := by
  apply LinearMap.ext
  intro x
  change (x * iUnit) * iUnit = -x
  rw [mul_assoc, iUnit_square]
  apply Quaternion.ext <;> norm_num

-- Review role: DIAGNOSTIC | QuaternionicGeneratorContraction.left_i_preserves_normSq
theorem left_i_preserves_normSq (x : ℍ) : normSq (left iUnit x) = normSq x := by
  change normSq (iUnit * x) = _
  rw [map_mul, iUnit_normSq, one_mul]

-- Review role: DIAGNOSTIC | QuaternionicGeneratorContraction.right_i_preserves_normSq
theorem right_i_preserves_normSq (x : ℍ) : normSq (right iUnit x) = normSq x := by
  change normSq (x * iUnit) = _
  rw [map_mul, iUnit_normSq, mul_one]

/-- Same nonzero quadratic and metric, different primitive contractions. -/
-- Review role: DIAGNOSTIC | QuaternionicGeneratorContraction.unit_i_contractions
theorem unit_i_contractions :
    contraction (left iUnit) = 0 ∧ contraction (right iUnit) = ![4, 0, 0] := by
  refine ⟨contraction_left iUnit, ?_⟩
  rw [contraction_right]
  funext k
  fin_cases k <;> norm_num [imaginary, iUnit]

/-- The existing horizontal boundary action in its sole quaternion coordinate. -/
-- Review role: SUPPORT | QuaternionicGeneratorContraction.spatial
def spatial (q : ℍ) : ℍ →ₗ[ℝ] ℍ := right (star q)

/-- Transport is the actual checked boundary-bracket transport. -/
-- Review role: BRIDGE | QuaternionicGeneratorContraction.spatial_bracket
theorem spatial_bracket (q : ℍ) (hq : normSq q = 1) (x y : ℍ) :
    beta (spatial q x) (spatial q y) = verticalAction q hq (beta x y) :=
  bracket_equivariant q hq (fun _ : Fin 1 => x) (fun _ => y)

-- Review role: BRIDGE | QuaternionicGeneratorContraction.spatial_gram
theorem spatial_gram (q : ℍ) (hq : normSq q = 1) (x y : ℍ) :
    horizontalGram (fun _ : Fin 1 => spatial q x) (fun _ => spatial q y) =
      horizontalGram (fun _ : Fin 1 => x) (fun _ => y) :=
  horizontalAction_preserves_gram q hq (fun _ : Fin 1 => x) (fun _ => y)

/-- Left generators commute with this horizontal right action. -/
-- Review role: BRIDGE | QuaternionicGeneratorContraction.left_intertwines
theorem left_intertwines (q b x : ℍ) : left b (spatial q x) = spatial q (left b x) := by
  exact (mul_assoc b x (star q)).symm

/-- The right generator's coefficient transforms by the same vertical conjugation. -/
-- Review role: MAIN | QuaternionicGeneratorContraction.right_intertwines
theorem right_intertwines (q : ℍ) (hq : normSq q = 1) (b x : ℍ) :
    right (conjugation q b) (spatial q x) = spatial q (right b x) := by
  have hu : star q * q = 1 := by rw [star_mul_self, hq, coe_one]
  change (x * star q) * (q * b * star q) = (x * b) * star q
  calc
    (x * star q) * (q * b * star q) = x * (star q * q) * b * star q := by
      simp only [mul_assoc]
    _ = (x * b) * star q := by rw [hu, mul_one]

/-- The calculated contraction follows the actual primitive vertical action. -/
-- Review role: MAIN | QuaternionicGeneratorContraction.right_contraction_transport
theorem right_contraction_transport (q : ℍ) (hq : normSq q = 1) (b : ℍ) :
    contraction (right (conjugation q b)) = verticalAction q hq (contraction (right b)) := by
  rw [contraction_right, contraction_right, map_smul, verticalAction_imaginary]

-- Review role: DIAGNOSTIC | QuaternionicGeneratorContraction.left_contraction_transport
theorem left_contraction_transport (q : ℍ) (hq : normSq q = 1) (b : ℍ) :
    contraction (left b) = verticalAction q hq (contraction (left b)) := by
  rw [contraction_left, map_zero]

/-- The same real coordinates used by the basis, with no scalar extension. -/
-- Review role: SUPPORT | QuaternionicGeneratorContraction.coordinates
def coordinates : ℍ ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)

-- Review role: BRIDGE | QuaternionicGeneratorContraction.coordinates_single
theorem coordinates_single (a : Fin 4) :
    coordinates.symm (Pi.single a 1) = quaternionBasis a := by
  symm
  change ((Basis.ofEquivFun coordinates : Basis (Fin 4) ℝ ℍ) : Fin 4 → ℍ) a = _
  rw [Basis.coe_ofEquivFun]

/-- The orthogonal matrix condition refers to the maintained boundary Gram form. -/
-- Review role: BRIDGE | QuaternionicGeneratorContraction.coordinates_gram
theorem coordinates_gram (x y : ℍ) :
    horizontalGram (fun _ : Fin 1 => x) (fun _ => y) =
      ∑ a : Fin 4, coordinates x a * coordinates y a := by
  have hx : coordinates x = ![x.re, x.imI, x.imJ, x.imK] := rfl
  have hy : coordinates y = ![y.re, y.imI, y.imJ, y.imK] := rfl
  rw [hx, hy]
  simp [horizontalGram, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]

-- Review role: SUPPORT | QuaternionicGeneratorContraction.coordinateBeta
def coordinateBeta : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] Vertical :=
  beta.compl₁₂ coordinates.symm.toLinearMap coordinates.symm.toLinearMap

-- Review role: SUPPORT | QuaternionicGeneratorContraction.coordinateBeta_apply
theorem coordinateBeta_apply (x y : Fin 4 → ℝ) :
    coordinateBeta x y = beta (coordinates.symm x) (coordinates.symm y) := rfl

-- Review role: SUPPORT | QuaternionicGeneratorContraction.coordinateMatrix
def coordinateMatrix (Q : ℍ →ₗ[ℝ] ℍ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (coordinates.toLinearMap.comp (Q.comp coordinates.symm.toLinearMap)).toMatrix'

-- Review role: BRIDGE | QuaternionicGeneratorContraction.coordinateMatrix_apply
theorem coordinateMatrix_apply (Q : ℍ →ₗ[ℝ] ℍ) (x : Fin 4 → ℝ) :
    coordinates.symm ((coordinateMatrix Q).mulVec x) = Q (coordinates.symm x) := by
  simp [coordinateMatrix, LinearMap.toMatrix'_mulVec]

/-- The concrete quaternion sum is exactly the general real primitive contraction. -/
-- Review role: BRIDGE | QuaternionicGeneratorContraction.coordinate_contraction
theorem coordinate_contraction (Q : ℍ →ₗ[ℝ] ℍ) :
    PrimitiveGeneratorContraction.contraction coordinateBeta (coordinateMatrix Q) =
      contraction Q := by
  unfold PrimitiveGeneratorContraction.contraction contraction
  apply Finset.sum_congr rfl
  intro a _
  rw [coordinateBeta_apply, coordinateMatrix_apply, coordinates_single]

/-- Changing the entire real orthonormal frame leaves this exact contraction unchanged. -/
-- Review role: MAIN | QuaternionicGeneratorContraction.orthogonal_basis_independent
theorem orthogonal_basis_independent (Q : ℍ →ₗ[ℝ] ℍ)
    (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.transpose * A = 1) :
    (∑ a : Fin 4, beta (coordinates.symm (A.mulVec (Pi.single a 1)))
      (Q (coordinates.symm (A.mulVec (Pi.single a 1))))) = contraction Q := by
  simpa only [coordinateBeta_apply, coordinateMatrix_apply, coordinate_contraction] using
    PrimitiveGeneratorContraction.orthogonal_basis_independent coordinateBeta A
      (coordinateMatrix Q) hA

end Drk.FPL.QuaternionicGeneratorContraction
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md

import Drk.Papers.DistinguishedReproducingKernel.KernelAutomorphismLift
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
The delta kernel on eight quaternion labels has exact kernel automorphisms
given by the explicit left-i and left-j permutation tables. Their generated complex RKHS unitaries
obey the genuine quaternionic inversion relation on arbitrary content.
This is a regression test of the operator-lift layer, not a DRK realization
or a scalar phase character. The larger RKHS carrier is retained throughout.
-/

noncomputable section
open scoped InnerProductSpace
open Drk.DRK.KernelAutomorphismLift

-- Labels in order: 1, i, -1, -i, j, k, -j, -k.
private abbrev Q8 := Fin 8
private abbrev Eight := EuclideanSpace ℂ Q8

private instance : RKHS ℂ Eight Q8 ℂ where
  coeCLM := ContinuousLinearMap.pi (fun i => PiLp.proj 2 _ i)
  coeCLM_injective := by
    intro x y h
    exact PiLp.ext (fun i => congrFun h i)

private theorem section_single (i : Q8) :
    RKHS.kerFun Eight i 1 = EuclideanSpace.single i 1 := by
  apply ext_inner_right ℂ
  intro f
  rw [RKHS.kerFun_inner, EuclideanSpace.inner_single_left]
  change ⟪(1 : ℂ), f.ofLp i⟫_ℂ = star (1 : ℂ) * f.ofLp i
  simp

private theorem kernel_delta (i j : Q8) :
    RKHS.kernel Eight i j 1 = if i = j then 1 else 0 := by
  rw [← RKHS.kerFun_apply, section_single]
  change (EuclideanSpace.single j (1 : ℂ) : Eight).ofLp i = _
  simp [EuclideanSpace.single, PiLp.single_apply]

private theorem permutation_kernel (e : Q8 ≃ Q8) (i j : Q8) :
    RKHS.kernel Eight (e i) (e j) 1 = RKHS.kernel Eight i j 1 := by
  simp only [kernel_delta, e.injective.eq_iff]

private def iAction : Q8 ≃ Q8 where
  toFun := ![1, 2, 3, 0, 5, 6, 7, 4]
  invFun := ![3, 0, 1, 2, 7, 4, 5, 6]
  left_inv := by decide
  right_inv := by decide

private def jAction : Q8 ≃ Q8 where
  toFun := ![4, 7, 6, 5, 2, 1, 0, 3]
  invFun := ![6, 5, 4, 7, 0, 3, 2, 1]
  left_inv := by decide
  right_inv := by decide

-- This test uses noncommuting order-four quaternion elements, not an
-- abelian or identity-action substitute for their conjugation relation.
example : iAction (iAction 0) ≠ 0 ∧ jAction (iAction 0) ≠ iAction (jAction 0) := by
  decide

example (x : Q8) :
    jAction (jAction x) = iAction (iAction x) ∧
      iAction (iAction (iAction (iAction x))) = x := by
  fin_cases x <;> decide

private theorem action_inversion (x : Q8) :
    jAction (iAction (jAction.symm x)) = iAction.symm x := by
  fin_cases x <;> decide

-- Coefficients survive exactly in arbitrary finite complex expansions.
example (c : Q8 →₀ ℂ) :
    lift jAction (permutation_kernel jAction)
      (Finsupp.linearCombination ℂ (fun x => RKHS.kerFun Eight x 1) c) =
      Finsupp.linearCombination ℂ (fun x => RKHS.kerFun Eight (jAction x) 1) c :=
  lift_finite_expansion jAction (permutation_kernel jAction) c

-- The quaternion relation holds for every completed RKHS vector. A
-- determinant or a one-dimensional phase representation is not inferred.
example (v : Eight) :
    lift jAction (permutation_kernel jAction)
      (lift iAction (permutation_kernel iAction)
        ((lift jAction (permutation_kernel jAction)).symm v)) =
      (lift iAction (permutation_kernel iAction)).symm v := by
  exact congrArg (fun U : Eight ≃ₗᵢ[ℂ] Eight => U v)
    (lift_inversion_relation jAction iAction (permutation_kernel jAction)
      (permutation_kernel iAction) action_inversion)

-- The same completed lift has the exact inverse-pullback evaluation law.
example (v : Eight) (x : Q8) :
    (lift jAction (permutation_kernel jAction) v) x = v (jAction.symm x) :=
  lift_evaluation jAction (permutation_kernel jAction) v x

#print axioms lift_section
#print axioms lift_finite_expansion
#print axioms lift_evaluation
#print axioms lift_unique
#print axioms lift_identity
#print axioms lift_composition
#print axioms lift_inverse_section
#print axioms lift_inverse
#print axioms lift_inversion_relation

import Drk.Papers.NoFreeParameters.GeneratedScalarCommutant

/-!
The real-plane regression identifies the commutant of a quarter-turn while
retaining the larger, noncommutative real endomorphism algebra. The abstract
checks keep the extra scalar-commutation premise in the ambient conclusion.
-/

noncomputable section
open Drk.FPL.GeneratedScalarCommutant

private abbrev Plane := ℝ × ℝ

private instance : FaithfulSMul (Plane →L[ℝ] Plane) Plane where
  eq_of_smul_eq_smul h := ContinuousLinearMap.ext h

private def J : Plane →L[ℝ] Plane :=
  (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

private def reflection : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem square_J : J * J = (-(1 ^ 2 : ℝ)) • (1 : Plane →L[ℝ] Plane) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext <;> simp [J]

private theorem generated_exhaustion (v : Plane) :
    ∃ q ∈ Algebra.adjoin ℝ {J}, q • ((1, 0) : Plane) = v := by
  refine ⟨v.1 • (1 : Plane →L[ℝ] Plane) + v.2 • J, ?_, ?_⟩
  · exact Subalgebra.add_mem _
      (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (by simp)) _)
  · ext <;> simp [ContinuousLinearMap.smul_def, J]

example : Subalgebra.centralizer ℝ {J} = Algebra.adjoin ℝ {J} :=
  centralizer_eq_adjoin J ((1, 0) : Plane) generated_exhaustion

example : Nonempty (Subalgebra.centralizer ℝ {J} ≃ₐ[ℝ] ℂ) :=
  ⟨centralizerComplexEquiv J (by norm_num) square_J ((1, 0) : Plane)
    generated_exhaustion⟩

-- Generated exhaustion does not identify the full endomorphism algebra.
private theorem reflection_does_not_commute : ¬ Commute reflection J := by
  intro h
  have hv := congrArg (fun T : Plane →L[ℝ] Plane => (T ((1, 0) : Plane)).2) h.eq
  norm_num [reflection, J, ContinuousLinearMap.mul_apply] at hv

example : Algebra.adjoin ℝ {J} ≠ ⊤ := by
  intro h
  apply reflection_does_not_commute
  have hr : reflection ∈ Algebra.adjoin ℝ {J} := by rw [h]; trivial
  exact (Algebra.commute_of_mem_adjoin_self hr).symm

section AbstractSuppliers

variable {A E : Type*} [NormedRing A] [NormedAlgebra ℝ A] [Nontrivial A]
    [AddCommGroup E] [Module A E] [FaithfulSMul A E]

example (Q : A) (u : E)
    (hexhaust : ∀ v : E, ∃ q ∈ Algebra.adjoin ℝ {Q}, q • u = v)
    (hcomm : ∀ a : A, ∀ v : E, a • (Q • v) = Q • (a • v)) :
    Algebra.adjoin ℝ {Q} = ⊤ :=
  adjoin_eq_top_of_action_commutes Q u hexhaust hcomm

example (Q : A) {w : ℝ} (hw : 0 < w)
    (hquad : Q * Q = (-(w ^ 2)) • (1 : A)) (u : E)
    (hC7 : letI := Drk.FPL.C7Euler.complexAction (E := E) Q hw hquad
      (Drk.FPL.C7Euler.generatedResponse Q hw hquad u).C7)
    (hcomm : ∀ a : A, Commute a Q) :
    Algebra.adjoin ℝ {Q} = ⊤ ∧ Nonempty (A ≃ₐ[ℝ] ℂ) :=
  ⟨adjoin_eq_top_of_c7 Q hw hquad u hC7 hcomm,
    ⟨ambientComplexEquivOfC7 Q hw hquad u hC7 hcomm⟩⟩

end AbstractSuppliers

#print axioms mem_adjoin_of_commute
#print axioms centralizer_eq_adjoin
#print axioms commute_of_action_commutes
#print axioms adjoin_eq_top_of_generated_exhaustion
#print axioms adjoin_eq_top_of_action_commutes
#print axioms centralizerComplexEquiv
#print axioms ambientComplexEquiv
#print axioms adjoin_eq_top_of_c7
#print axioms ambientComplexEquivOfC7

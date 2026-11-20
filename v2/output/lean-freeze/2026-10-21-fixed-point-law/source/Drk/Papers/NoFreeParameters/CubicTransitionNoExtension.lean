import Drk.Papers.NoFreeParameters.QuaternionicCircleContraction
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic

/-!
An elementary nonzero-winding obstruction for a scalar transition function.
The exponential covering is used directly: a loop with nonzero logarithmic
increment cannot contract through nonzero complex values. A homotopy may move
its base point; dividing by that moving base value converts it into a relative
homotopy, so no fixed-base-point assumption is inserted.

This is the topological step needed to test the actual compact cubic chart
transition. It does not derive descent of the reproductive kernel line to a
quaternionic or octonionic compact base.
-/

noncomputable section
namespace Drk.FPL.CubicTransitionNoExtension

open unitInterval Topology

/-- A closed family beginning at exp(sω), ending at a constant loop, cannot
remain nonzero when ω is nonzero. The exponential covering calculates the
obstruction; no winding number or no-nullhomotopy premise is supplied. -/
-- Review role: MAIN | CubicTransitionNoExtension.no_nonzero_period_homotopy
theorem no_nonzero_period_homotopy (ω : ℂ) (hω : ω ≠ 0)
    (F : I × I → ℂ) (hcont : Continuous F) (hnonzero : ∀ p, F p ≠ 0)
    (hstart : ∀ s : I, F (0, s) = Complex.exp ((s : ℂ) * ω))
    (hend : ∀ s : I, F (1, s) = F (1, 0))
    (hclosed : ∀ t : I, F (t, 1) = F (t, 0)) : False := by
  let p : C(ℂ, {z : ℂ // z ≠ 0}) :=
    ⟨fun z => ⟨Complex.exp z, Complex.exp_ne_zero z⟩, by fun_prop⟩
  let L : C(I, ℂ) := ⟨fun s => (s : ℂ) * ω, by fun_prop⟩
  let Z : C(I, ℂ) := .const I 0
  have hzero : F (0, 0) = 1 := by simpa using hstart 0
  have hωexp : Complex.exp ω = 1 := by
    have h := hclosed 0
    rw [hstart, hzero] at h
    simpa using h
  let H : (p.comp L).HomotopyRel (p.comp Z) {0, 1} :=
    { toFun := fun ts => ⟨F ts / F (ts.1, 0), div_ne_zero (hnonzero _) (hnonzero _)⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact hcont.div (hcont.comp (continuous_fst.prodMk continuous_const))
          (fun ts => hnonzero (ts.1, 0))
      map_zero_left := by
        intro s
        apply Subtype.ext
        change F (0, s) / F (0, 0) = Complex.exp ((s : ℂ) * ω)
        rw [hzero, div_one, hstart]
      map_one_left := by
        intro s
        apply Subtype.ext
        change F (1, s) / F (1, 0) = Complex.exp 0
        rw [hend, div_self (hnonzero _), Complex.exp_zero]
      prop' := by
        intro t s hs
        rcases Set.mem_insert_iff.mp hs with hs | hs
        · subst s
          apply Subtype.ext
          change F (t, 0) / F (t, 0) = Complex.exp ((0 : ℂ) * ω)
          simp [hnonzero]
        · have hs : s = 1 := Set.mem_singleton_iff.mp hs
          subst s
          apply Subtype.ext
          change F (t, 1) / F (t, 0) = Complex.exp ((1 : ℂ) * ω)
          rw [hclosed, div_self (hnonzero _), one_mul, hωexp] }
  have hrelative : L.HomotopicRel Z {0, 1} :=
    (Complex.isCoveringMap_exp.homotopicRel_iff_comp
      (f₀ := L) (f₁ := Z) (S := {0, 1})
      ⟨0, by simp, by simp [L, Z]⟩).mpr ⟨H⟩
  have h := hrelative.fst_eq_snd (x := (1 : I)) (by simp)
  apply hω
  simpa [L, Z] using h

/-- The calculated cubic circle transition has logarithmic increment 6πi,
so it cannot be the boundary of a nonzero scalar homotopy. -/
-- Review role: MAIN | CubicTransitionNoExtension.no_nonzero_cubic_homotopy
theorem no_nonzero_cubic_homotopy
    (F : I × I → ℂ) (hcont : Continuous F) (hnonzero : ∀ p, F p ≠ 0)
    (hstart : ∀ s : I, F (0, s) =
      Complex.exp (((6 * Real.pi : ℝ) : ℂ) * Complex.I * (s : ℂ)))
    (hend : ∀ s : I, F (1, s) = F (1, 0))
    (hclosed : ∀ t : I, F (t, 1) = F (t, 0)) : False := by
  have hperiod : (((6 * Real.pi : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    apply mul_ne_zero _ Complex.I_ne_zero
    exact_mod_cast (mul_ne_zero (by norm_num : (6 : ℝ) ≠ 0) Real.pi_ne_zero)
  apply no_nonzero_period_homotopy (((6 * Real.pi : ℝ) : ℂ) * Complex.I)
    hperiod F hcont hnonzero
  · intro s
    rw [hstart]
    congr 1
    ring
  · exact hend
  · exact hclosed

/-- No continuous nowhere-zero scalar transition on the actual quaternionic
units can restrict to a nonzero integer weight on their complex circle.
The circle contraction is the calculated quaternionic formula, not a supplied
null-homotopy hypothesis. The integer may be negative (in particular -3). -/
-- Review role: MAIN | CubicTransitionNoExtension.no_nonzero_circle_weight
theorem no_nonzero_circle_weight (n : ℤ) (hn : n ≠ 0)
    (g : QuaternionicPhaseCharacter.PhaseGroup → ℂ) (hcont : Continuous g)
    (hnonzero : ∀ q, g q ≠ 0)
    (hcircle : ∀ t : ℝ,
      g (QuaternionicPhaseEmbedding.circleEmbedding (ActualPhaseCharacter.realPhase t)) =
        Complex.exp ((((n : ℝ) * t : ℝ) : ℂ) * Complex.I)) : False := by
  let ω : ℂ := (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I)
  have hω : ω ≠ 0 := by
    apply mul_ne_zero _ Complex.I_ne_zero
    exact_mod_cast (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
      Real.pi_ne_zero) (by exact_mod_cast hn : (n : ℝ) ≠ 0))
  apply no_nonzero_period_homotopy ω hω
    (fun ts => g (QuaternionicCircleContraction.loopContraction ts))
    (hcont.comp QuaternionicCircleContraction.loopContraction_continuous)
    (fun ts => hnonzero _)
  · intro s
    rw [QuaternionicCircleContraction.loopContraction_start, hcircle]
    congr 1
    dsimp [ω]
    push_cast
    ring
  · intro s
    rw [QuaternionicCircleContraction.loopContraction_finish,
      QuaternionicCircleContraction.loopContraction_finish]
  · intro t
    rw [QuaternionicCircleContraction.loopContraction_closed]

end Drk.FPL.CubicTransitionNoExtension
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md

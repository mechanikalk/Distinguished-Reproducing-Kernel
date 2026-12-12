import Drk.Papers.NoFreeParameters.CarriedAnchorFrame
import Drk.Papers.NoFreeParameters.ClosureConnections
import Mathlib.Data.Fin.Basic

/-!
A selection route through the symmetry of the SAME carried input.

In complex dimension greater than two, determinant-one unitary changes fixing
one coordinate anchor can move every nonzero transverse vector. Consequently
a nonzero transverse response determined covariantly by that anchor (with
determinant data and all other relevant input fixed) forces dimension two.
The double sign flips are constructed and their determinant and unitarity
proved. No rank, exhaustion, commutator, or quadratic premise is used.

Presentation independence also forces an actual output to respect a symmetry
relating two already allowed presentations of the same input. A moved response
therefore gives a presentation obstruction, without a returned-kernel defect.

These are conditional bridges, not new datum clauses. To apply them universally
one must calculate a nonzero transverse actual response and its input-stabilizer
symmetry. Extra whole-state content is retained and may break that symmetry.
Neither proper carriage nor arbitrary horizontal input variation supplies the
needed fixed-input calculation. The existing C2 companion is a construction
motivating this route, not evidence that every realization uses it.
-/

noncomputable section
namespace Drk.FPL.IntrinsicCompanionSelection

open Matrix

/-- A determinant-preserving change fixing the anchor moves any nonzero
transverse vector when at least two complementary coordinates are available. -/
-- Review role: SUPPORT | IntrinsicCompanionSelection.exists_det_one_unitary_fixing_coordinate_moving_vector
theorem exists_det_one_unitary_fixing_coordinate_moving_vector
    {n : ℕ} (hn : 2 < n) (a : Fin n) (v : Fin n → ℂ)
    (hva : v a = 0) (hv : v ≠ 0) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 ∧ U.det = 1 ∧
      U.mulVec (Pi.single a (1 : ℂ)) = Pi.single a (1 : ℂ) ∧ U.mulVec v ≠ v := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hja : j ≠ a := by
    intro h
    exact hj (h ▸ hva)
  obtain ⟨k, hka, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt a j hn
  let d : Fin n → ℂ := fun i =>
    (if i = j then -1 else 1) * (if i = k then -1 else 1)
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal d
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · change (Matrix.diagonal d).conjTranspose * Matrix.diagonal d = 1
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    have hd : (fun i => star (d i) * d i) = fun _ => (1 : ℂ) := by
      funext i
      dsimp [d]
      split_ifs <;> norm_num
    change (Matrix.diagonal (fun i => star (d i) * d i)) = 1
    rw [hd, Matrix.diagonal_one]
  · change (Matrix.diagonal d).det = 1
    rw [Matrix.det_diagonal]
    change (∏ i, ((if i = j then (-1 : ℂ) else 1) *
      (if i = k then -1 else 1))) = 1
    rw [Finset.prod_mul_distrib]
    simp
  · funext i
    change (Matrix.diagonal d).mulVec (Pi.single a (1 : ℂ)) i =
      (Pi.single a (1 : ℂ) : Fin n → ℂ) i
    rw [Matrix.mulVec_diagonal]
    by_cases hi : i = a
    · subst i
      simp [d, Ne.symm hja, Ne.symm hka]
    · simp [hi]
  · intro heq
    have hh := congrFun heq j
    change (Matrix.diagonal d).mulVec v j = v j at hh
    rw [Matrix.mulVec_diagonal] at hh
    have hneg : d j = -1 := by simp [d, Ne.symm hkj]
    rw [hneg] at hh
    have hz : v j = 0 := by linear_combination -(1 / 2 : ℂ) * hh
    exact hj hz

/-- Only the response at one anchor is needed. Covariance must describe this
response with the remaining input, including the determinant datum, fixed. -/
-- Review role: ALTERNATIVE | IntrinsicCompanionSelection.dimension_le_two_of_equivariant_transverse_response
theorem dimension_le_two_of_equivariant_transverse_response
    {n : ℕ} (a : Fin n) (F : (Fin n → ℂ) → (Fin n → ℂ))
    (hcov : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      F (U.mulVec (Pi.single a (1 : ℂ))) =
        U.mulVec (F (Pi.single a (1 : ℂ))))
    (horth : F (Pi.single a (1 : ℂ)) a = 0)
    (hne : F (Pi.single a (1 : ℂ)) ≠ 0) : n ≤ 2 := by
  by_contra! hn
  obtain ⟨U, hU, hdet, hfix, hmove⟩ :=
    exists_det_one_unitary_fixing_coordinate_moving_vector hn a
      (F (Pi.single a (1 : ℂ))) horth hne
  have heq := hcov U hU hdet
  rw [hfix] at heq
  exact hmove heq.symm

/-- The same nonzero transverse response excludes dimension one. Dimension
zero has no anchor. No separately supplied lower dimension bound is needed. -/
-- Review role: ALTERNATIVE | IntrinsicCompanionSelection.dimension_eq_two_of_equivariant_transverse_response
theorem dimension_eq_two_of_equivariant_transverse_response
    {n : ℕ} (a : Fin n) (F : (Fin n → ℂ) → (Fin n → ℂ))
    (hcov : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      F (U.mulVec (Pi.single a (1 : ℂ))) =
        U.mulVec (F (Pi.single a (1 : ℂ))))
    (horth : F (Pi.single a (1 : ℂ)) a = 0)
    (hne : F (Pi.single a (1 : ℂ)) ≠ 0) : n = 2 := by
  have hle := dimension_le_two_of_equivariant_transverse_response a F hcov horth hne
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    exact Fin.elim0 a
  have hn1 : n ≠ 1 := by
    intro h
    subst n
    apply hne
    funext j
    have hj : j = a := Subsingleton.elim _ _
    simpa only [hj] using horth
  omega

section Presentations

open Filter Topology Drk.DRK

variable {Kernel State I : Type*} [Zero Kernel]
  [TopologicalSpace (Kernel × State)] [T2Space (Kernel × State)]

/-- Symmetry relating two already allowed presentations fixes their actual
common output. The covariance of the presentation values is a construction
calculation; no new presentation is declared allowed by this theorem. -/
-- Review role: BRIDGE | IntrinsicCompanionSelection.output_fixed_of_allowed_presentation_symmetry
theorem output_fixed_of_allowed_presentation_symmetry
    (A : Analytic.Presentations State (Kernel × State) I)
    (l : Filter I) [NeBot l]
    (P : ClosureProposal Kernel State) (hreal : Analytic.Realizes A l P)
    {s : State} {output : Kernel × State} (hout : P.action s = some output)
    (g : (Kernel × State) → (Kernel × State)) (hg : Continuous g)
    (p q : A.presentation s)
    (hcov : ∀ᶠ i in l, A.value s p i = g (A.value s q i)) :
    g output = output := by
  have hs := (hreal s output).mp hout
  have hlim := (hg.tendsto output).comp (hs q)
  have hp : Tendsto (A.value s p) l (𝓝 (g output)) :=
    hlim.congr' (by filter_upwards [hcov] with i hi; exact hi.symm)
  exact tendsto_nhds_unique hp (hs p)

/-- A symmetry moving the represented response prevents this proposed output
from being the actual limit. This is a presentation obstruction, not an
assertion that a nonzero matrix residual causes kernel drift. -/
-- Review role: BRIDGE | IntrinsicCompanionSelection.moved_response_excludes_actual_output
theorem moved_response_excludes_actual_output
    {V : Type*}
    (A : Analytic.Presentations State (Kernel × State) I)
    (l : Filter I) [NeBot l]
    (P : ClosureProposal Kernel State) (hreal : Analytic.Realizes A l P)
    {s : State} {output : Kernel × State}
    (g : (Kernel × State) → (Kernel × State)) (hg : Continuous g)
    (p q : A.presentation s)
    (hcov : ∀ᶠ i in l, A.value s p i = g (A.value s q i))
    (response : Kernel × State → V) (U : V → V)
    (hrep : response (g output) = U (response output))
    (hmoved : U (response output) ≠ response output) :
    P.action s ≠ some output := by
  intro hout
  have hfix := output_fixed_of_allowed_presentation_symmetry A l P hreal hout g hg p q hcov
  apply hmoved
  rw [← hrep, hfix]

end Presentations
end Drk.FPL.IntrinsicCompanionSelection

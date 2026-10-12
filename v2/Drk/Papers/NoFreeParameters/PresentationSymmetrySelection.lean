import Drk.Papers.NoFreeParameters.PhasePresentationSelection

/-!
Master selection bridge for one actual output of one realized presentation
family. Calculated same-input presentation transport fixes the actual output;
a covariant noncollinear vector readout then forces complex dimension two.

The transverse vector is constructed from that readout, not supplied as an
independent companion. No quadratic, commutator formula, frame determinant,
or separately imposed lower dimension bound occurs in this argument.

Realizes transfers the calculated presentation identities. It does not assert
those identities or noncollinearity for an arbitrary presentation family.
In particular, the Fin 2 determinant reconstruction is not an arbitrary-n
supplier of this theorem's noncollinearity premise. No datum clause changes.
-/

noncomputable section
namespace Drk.FPL.PresentationSymmetrySelection

open Matrix Filter Topology Drk.DRK SymmetricCandidateStates

/-- Subtracting the anchor component supplies the transverse witness from
the same fixed, noncollinear vector. This also excludes dimension one. -/
-- Review role: BRIDGE | PresentationSymmetrySelection.dimension_two_of_fixed_noncollinear_response
theorem dimension_two_of_fixed_noncollinear_response {n : ℕ}
    (a : Fin n) (v : Vec n)
    (hnoncol : ¬ ∃ c : ℂ, v = c • coordinateAnchor a)
    (hfixed : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (coordinateAnchor a) = coordinateAnchor a → U.mulVec v = v) :
    n = 2 := by
  let w := v - v a • coordinateAnchor a
  have horth : w a = 0 := by simp [w, coordinateAnchor]
  have hne : w ≠ 0 := by
    intro h
    exact hnoncol ⟨v a, sub_eq_zero.mp h⟩
  apply dimension_two_of_stabilizer_fixed_response a w horth hne
  intro U hU hdet hanchor
  dsimp [w]
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hanchor, hfixed U hU hdet hanchor]

section Presentations

variable {K S I : Type*} [Zero K] [TopologicalSpace (K × S)]

/-- Full-output chain: Realizes, calculated transport of two allowed
presentations of the same input, output fixedness, and dimension two.
Continuity is needed only for output transport, not for the readout. -/
-- Review role: BRIDGE | PresentationSymmetrySelection.dimension_two_of_actual_presentations
theorem dimension_two_of_actual_presentations [T2Space (K × S)] {n : ℕ}
    (A : Analytic.Presentations S (K × S) I) (l : Filter I) [NeBot l]
    (P : ClosureProposal K S) (hreal : Analytic.Realizes A l P)
    {s : S} {output : K × S} (hout : P.action s = some output)
    (a : Fin n)
    (g : Matrix (Fin n) (Fin n) ℂ → (K × S) → K × S)
    (readout : K × S → Vec n)
    (htransport : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (coordinateAnchor a) = coordinateAnchor a →
      Continuous (g U) ∧
        (∃ p q : A.presentation s,
          ∀ᶠ j in l, A.value s p j = g U (A.value s q j)) ∧
        readout (g U output) = U.mulVec (readout output))
    (hnoncol : ¬ ∃ c : ℂ, readout output = c • coordinateAnchor a) :
    n = 2 := by
  apply dimension_two_of_fixed_noncollinear_response a (readout output) hnoncol
  intro U hU hdet hanchor
  obtain ⟨hg, ⟨p, q, hstage⟩, hreadout⟩ := htransport U hU hdet hanchor
  have hfixed := IntrinsicCompanionSelection.output_fixed_of_allowed_presentation_symmetry
    A l P hreal hout (g U) hg p q hstage
  rw [hfixed] at hreadout
  exact hreadout.symm

/-- Readout-only version: a calculated finite vector readout suffices. No
whole-output topology separation, transport continuity, or separate readout
covariance premise is needed when its stage identity is calculated directly. -/
-- Review role: BRIDGE | PresentationSymmetrySelection.dimension_two_of_actual_readout_presentations
theorem dimension_two_of_actual_readout_presentations {n : ℕ}
    (A : Analytic.Presentations S (K × S) I) (l : Filter I) [NeBot l]
    (P : ClosureProposal K S) (hreal : Analytic.Realizes A l P)
    {s : S} {output : K × S} (hout : P.action s = some output)
    (a : Fin n) (readout : K × S → Vec n) (hr : Continuous readout)
    (hstage : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.det = 1 →
      U.mulVec (coordinateAnchor a) = coordinateAnchor a →
      ∃ p q : A.presentation s, ∀ᶠ j in l,
        readout (A.value s p j) = U.mulVec (readout (A.value s q j)))
    (hnoncol : ¬ ∃ c : ℂ, readout output = c • coordinateAnchor a) :
    n = 2 := by
  apply dimension_two_of_fixed_noncollinear_response a (readout output) hnoncol
  intro U hU hdet hanchor
  obtain ⟨p, q, hcalc⟩ := hstage U hU hdet hanchor
  exact (PhasePresentationSelection.readout_transport_of_presentations
    A l P hreal hout hout readout hr U p q hcalc).symm

end Presentations
end Drk.FPL.PresentationSymmetrySelection

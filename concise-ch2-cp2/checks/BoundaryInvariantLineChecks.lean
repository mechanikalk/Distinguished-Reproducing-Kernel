import Drk.Papers.NoFreeParameters.BoundaryInvariantLine

open Module Drk.FPL.BoundaryInvariantLine

-- A real one-dimensional output is allowed under the trivial action.
example : HasInvariantLine (fun _ : Unit ↦ LinearEquiv.refl ℝ ℝ) := by
  refine ⟨⊤, ?_, fun _ _ _ ↦ Submodule.mem_top⟩
  simp

-- The dimension-one hypothesis cannot be omitted from the obstruction.
example (rho : Unit → (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ))
    (hirr : Drk.FPL.BoundaryInvariantLine.Irreducible rho) : ¬ HasInvariantLine rho := by
  apply not_hasInvariantLine_of_irreducible hirr
  simp

-- A genuinely zero-dimensional real module has no output line.
example (rho : Unit → (Fin 0 → ℝ) ≃ₗ[ℝ] (Fin 0 → ℝ)) :
    ¬ HasInvariantLine rho := not_hasInvariantLine_of_subsingleton

-- The sign action preserves the line as a set.
example : HasInvariantLine (fun _ : Unit ↦ (LinearEquiv.neg ℝ : ℝ ≃ₗ[ℝ] ℝ)) := by
  refine ⟨⊤, ?_, fun _ _ _ ↦ Submodule.mem_top⟩
  simp

-- Nevertheless the same action has no nonzero fixed vector.
example (x : ℝ) (hfixed : (LinearEquiv.neg ℝ : ℝ ≃ₗ[ℝ] ℝ) x = x) : x = 0 := by
  exact CharZero.neg_eq_self_iff.mp hfixed

-- The obstruction accepts one supplied output line at the fixed data.
example {G V : Type*} [AddCommGroup V] [Module ℝ V]
    (rho : G → V ≃ₗ[ℝ] V) (hirr : Drk.FPL.BoundaryInvariantLine.Irreducible rho)
    (hdim : 1 < finrank ℝ V) (L : Submodule ℝ V)
    (hrank : finrank ℝ L = 1) (hinv : Invariant rho L) : False :=
  invariant_line_obstruction hirr hdim L hrank hinv

#print axioms Invariant
#print axioms HasInvariantLine
#print axioms Drk.FPL.BoundaryInvariantLine.Irreducible
#print axioms invariant_span_singleton_iff
#print axioms hasInvariantLine_iff
#print axioms not_hasInvariantLine_of_irreducible
#print axioms invariant_line_obstruction
#print axioms not_hasInvariantLine_of_subsingleton
#print axioms not_hasInvariantLine_of_finrank_zero
#print axioms invariant_map
#print axioms hasInvariantLine_transport
#print axioms invariant_span_transport

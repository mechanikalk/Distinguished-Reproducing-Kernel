import Drk.Papers.NoFreeParameters.OctonionicInverterPath

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL.OctonionicInverterPath
open Drk.FPL.OctonionicBoundaryObstruction Drk.FPL.OctonionicCompactPhaseAudit

-- The complete octonion multiplication, not only selected coordinate
-- products or norms, is preserved at every real parameter.
example (t : ℝ) (x y : Horizontal) :
    octMul (transport t x) (transport t y) = transport t (octMul x y) :=
  transport_product t x y

-- The same path preserves the explicit Euclidean metric used by the
-- boundary model, rather than the unrelated coordinate sup norm.
example (t : ℝ) (x y : Horizontal) :
    (transport t x).1 * (transport t y).1 + gram (transport t x).2 (transport t y).2 =
      x.1 * y.1 + gram x.2 y.2 := transport_metric t x y

example (t : ℝ) (x y : Horizontal) :
    beta (transport t x) (transport t y) = vertical t (beta x y) :=
  transport_bracket t x y

-- Both endpoints are literal existing maps on the full carrier.
example (x : Horizontal) : transport 0 x = x ∧ transport Real.pi x = inverter x :=
  ⟨transport_zero x, transport_pi x⟩

-- Continuity holds for varying boundary inputs as well as varying path time.
example (x : ℝ → Horizontal) (hx : Continuous x) :
    Continuous (fun t => transport t (x t)) := by
  have hp : Continuous (fun t : ℝ => (t, x t)) := continuous_id.prodMk hx
  convert transport_continuous.comp hp using 1

-- Midway, the real slice remains inside itself but its imaginary coordinates
-- mix. This is not a path of complex-linear slice maps.
example : transport (Real.pi / 2) (slice (![Complex.I, 0] : Fin 2 → ℂ)) =
    slice (![0, -Complex.I] : Fin 2 → ℂ) := by
  rw [transport_slice]
  congr 1
  ext i
  fin_cases i <;> apply Complex.ext <;> simp

-- The real first coordinate remains fixed along the SAME path.
example (t : ℝ) : transport t (slice (![1, 0] : Fin 2 → ℂ)) =
    slice (![1, 0] : Fin 2 → ℂ) := by
  rw [transport_slice]
  congr 1
  ext i
  fin_cases i <;> apply Complex.ext <;> simp

-- Inverses are built into the real linear equivalences, not postulated.
example (t : ℝ) (x : Horizontal) : (transport t).symm (transport t x) = x :=
  (transport t).symm_apply_apply x

#print axioms Drk.FPL.OctonionicInverterPath.vertical_gram
#print axioms Drk.FPL.OctonionicInverterPath.vertical_cross
#print axioms Drk.FPL.OctonionicInverterPath.transport_metric
#print axioms Drk.FPL.OctonionicInverterPath.transport_product
#print axioms Drk.FPL.OctonionicInverterPath.transport_bracket
#print axioms Drk.FPL.OctonionicInverterPath.transport_slice
#print axioms Drk.FPL.OctonionicInverterPath.transport_continuous
#print axioms Drk.FPL.OctonionicInverterPath.transport_zero
#print axioms Drk.FPL.OctonionicInverterPath.transport_pi

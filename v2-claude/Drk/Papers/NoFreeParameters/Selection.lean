import Drk.Papers.NoFreeParameters.ReturnRealization
import Drk.Papers.NoFreeParameters.Exhaustion

/-!
The paper's dimension argument, with its inputs named honestly.

`fpl_conditional` is FPL "Dimension Two": if the boundary response `V` is
the complex line through the response seed (C7, in the AMBIENT complex
structure of `H`) and `V` has the complex-hyperbolic count `n − 1`, then
`n = 2`. Both inputs are hypotheses. Nothing in this development derives
either from the DRK datum; see `Drk.FPL.OpenObligations`.

`c7_of_return_containment` is the single surviving "containment gives C7"
lemma. Its containment premise is equivalent to C7 for these transports
(`Exhaustion.ResponseData.scalar_containment_iff_c7`), so it is a
reformulation, not a derivation.
-/

noncomputable section
namespace Drk.FPL

open Drk.DRK

namespace Selection

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Preservation of a positive response norm prevents loss of any admitted direction. -/
theorem norm_preserving_response_injective (A : Submodule ℂ H) (T : H →ₗ[ℂ] H)
    (hmetric : ∀ x ∈ A, ‖T x‖ = ‖x‖) : Set.InjOn T A := by
  intro x hx y hy hxy
  have hm := hmetric (x - y) (A.sub_mem hx hy)
  rw [map_sub, hxy, sub_self, norm_zero] at hm
  exact sub_eq_zero.mp (norm_eq_zero.mp hm.symm)

/-- An injective linear map from the admitted response into a finite-dimensional
absorber that it already contains forces equality. The containment premise
carries the content. -/
theorem exhaustion_of_finite_metric_channel (R : Exhaustion.ResponseData H)
    [FiniteDimensional ℂ R.absorber] (T : H →ₗ[ℂ] H)
    (hmetric : ∀ x ∈ R.admitted, ‖T x‖ = ‖x‖)
    (hchannel : ∀ x ∈ R.admitted, T x ∈ R.absorber) : R.C7 := by
  let f : R.admitted →ₗ[ℂ] R.absorber :=
    (T.domRestrict R.admitted).codRestrict R.absorber (fun x => hchannel x x.property)
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact (norm_preserving_response_injective R.admitted T hmetric)
      x.property y.property (congrArg Subtype.val hxy)
  letI : FiniteDimensional ℂ R.admitted := FiniteDimensional.of_injective f hf
  exact (Submodule.eq_of_le_of_finrank_le R.absorber_le
    (LinearMap.finrank_le_finrank_of_injective hf)).symm

end Generic

end Selection

namespace ReturnRealization

section Realization

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
variable (R : ReturnRealization X H)

/-- Containment of the returned response in the absorber gives C7, through
the inverse identity `x = 2a·Tx − T(Tx)`. No finiteness is used. -/
theorem c7_of_return_containment (D : Exhaustion.ResponseData H)
    (hchannel : ∀ v ∈ D.admitted, R.T v ∈ D.absorber) : D.C7 :=
  D.c7_of_return_identity R.T ((2 * R.a : ℝ) : ℂ) R.inverse_identity hchannel

/-- The complex line through the response seed, in the ambient structure. -/
def line : Submodule ℂ H := Submodule.span ℂ {R.u}

theorem line_finrank : Module.finrank ℂ R.line = 1 :=
  finrank_span_singleton R.u_ne_zero

/-- FPL "Dimension Two". `hC7` is the paper's C7 for this boundary response;
`hcount` is the paper's CR count. Both are inputs. -/
theorem fpl_conditional (V : Submodule ℂ H) (hC7 : V = R.line)
    {n : ℕ} (hcount : Module.finrank ℂ V = n - 1) : n = 2 := by
  rw [hC7, R.line_finrank] at hcount
  omega

/-- Under the same two inputs, `CH¹` (count zero) is impossible. -/
theorem dimension_one_excluded (V : Submodule ℂ H)
    (hcount : Module.finrank ℂ V = 0) : V ≠ R.line := by
  intro h
  rw [h, R.line_finrank] at hcount
  omega

/-- Under the same two inputs, `CHⁿ` with `n ≥ 3` fails C7. -/
theorem higher_dimensions_excluded (V : Submodule ℂ H) {n : ℕ} (hn : 3 ≤ n)
    (hcount : Module.finrank ℂ V = n - 1) : V ≠ R.line := by
  intro h
  rw [h, R.line_finrank] at hcount
  omega

/-- Everything the selected branch carries, in one statement: the generated
scalar field, the normalized complex structure, the Euler half-return, one
complex boundary dimension and `n = 2`. -/
theorem conclusions (V : Submodule ℂ H) (hC7 : V = R.line)
    {n : ℕ} (hcount : Module.finrank ℂ V = n - 1) :
    Module.finrank ℝ (Algebra.adjoin ℝ {R.Q}) = 2 ∧
      EulerAlgebra.normalized R.Q R.ω * EulerAlgebra.normalized R.Q R.ω = -1 ∧
      NormedSpace.exp ((Real.pi / R.ω) • R.Q) + 1 = 0 ∧
      Module.finrank ℂ V = 1 ∧ n = 2 :=
  ⟨R.algebra_finrank, R.normalized_square, R.euler_half_return,
    by rw [hC7]; exact R.line_finrank, R.fpl_conditional V hC7 hcount⟩

end Realization

end ReturnRealization
end Drk.FPL

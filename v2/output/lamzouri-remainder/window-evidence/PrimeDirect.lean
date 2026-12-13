import PrimeDirectSigns
import PrimeDirectPoles
import PrimeDirectExamples
import PrimeDirectHarmonics
import PrimeDirectDiagonal
import PrimePlaneScalars

/-!
# Direct compact responses versus a scalar-linear conic

An encoding that diagonalizes all nonzero scalar actions exists abstractly.
No separating conic made from the finite expression language below even
implements doubling by a fixed complex projective matrix. The negative
statement allows the chosen expressions and depths to depend on the input.
-/

namespace CompactDualSpectrum.Direct
open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Plane
local instance : Fact pR.Prime := ⟨p256_field_prime⟩
local instance : Fact nR.Prime := ⟨Transport.order_prime⟩

/-- A matrix can depend on the scalar, but must work on every point. -/
def ScalarChart (z : P256.E.Point → ℂ) : Prop :=
  Function.Injective z ∧ ∀ k : ℕ, (k : ZMod nR) ≠ 0 →
    ∃ (M : Module.End ℂ V) (hM : Function.Injective M),
      ∀ P, Projectivization.map M hM (conicPoint (z P)) = conicPoint (z (k • P))

theorem abstract_chart : ∃ z, ScalarChart z := by
  obtain ⟨z,χ,hi,_,_,h⟩ := exists_scalar_parameter
  refine ⟨z,hi,fun k hk => ?_⟩
  have hn : χ (k : ZMod nR) ≠ 0 := ((isUnit_iff_ne_zero.mpr hk).map χ).ne_zero
  refine ⟨conicDiag _,(conicDiag_bijective hn).1,fun P => ?_⟩
  rw [conic_translate hn, h]

/-- Both native periods, field and group, and all their harmonics are included. -/
theorem native_phases {z w : ℂ} (hz : z^pR = 1) (hw : w^nR = 1) (i j : ℕ) :
    z^i ∈ H ∧ w^j ∈ H := by
  have hp : Odd pR := Nat.odd_iff.mpr (by decide +kernel)
  have hn : Odd nR := Nat.odd_iff.mpr (by decide +kernel)
  exact ⟨H.pow_mem (H_odd_root hp hz) i, H.pow_mem (H_odd_root hn hw) j⟩

/-- The field criterion applies even to an arbitrary matrix, regardless
of whether the coefficients of the matrix belong to the field. -/
theorem harmonic_no_double (z : P256.E.Point → ℂ)
    (hz : ∀ P, z P ∈ H) (hi : Function.Injective z)
    (M : Module.End ℂ V) (hM : Function.Injective M) :
    ¬ ∀ P, Projectivization.map M hM (conicPoint (z P)) =
             conicPoint (z ((2 : ℕ) • P)) := by
  intro hr
  exact no_conic_double H H_no_two z hz hi M
    (conic_step z (fun P => (2 : ℕ) • P) M hM hr)

/-- The missing values in the abstract construction necessarily leave H. -/
theorem must_leave_field {z : P256.E.Point → ℂ} (h : ScalarChart z) :
    ∃ P, z P ∉ H := by
  by_contra! hz
  obtain ⟨M,hM,hr⟩ := h.2 2 (by decide +kernel)
  exact harmonic_no_double z hz h.1 M hM hr

/-- Inputs to the finite expression language are canonical coordinates.
The origin uses (0,0) and can be treated separately by the rules. -/
def digits (P : P256.E.Point) : ℕ × ℕ := (raw P).getD (0,0)

/-- A permissive output specification. Different points can take different
branches, use different finite depths and use different periods. -/
def FiniteHarmonics (z : P256.E.Point → ℂ) : Prop :=
  ∀ P, ∃ (steps : ℕ → FourierExpr × FourierExpr) (depth : ℕ) (out : FourierExpr),
    let v := FourierExpr.evolve steps (digits P).1 (digits P).2 depth
    z P = out.eval v.1 v.2

theorem FiniteHarmonics.mem {z : P256.E.Point → ℂ} (hs : FiniteHarmonics z)
    (P : P256.E.Point) : z P ∈ H := by
  obtain ⟨steps,j,out,ho⟩ := hs P
  have he := FourierExpr.evolve_mem steps (by simp : ((digits P).1 : ℂ) ∈ H)
    (by simp : ((digits P).2 : ℂ) ∈ H) j
  rw [ho]
  exact out.eval_mem he.1 he.2

theorem no_finite_harmonic_scalar_chart (z : P256.E.Point → ℂ) (hs : FiniteHarmonics z) :
    ¬ ScalarChart z := by
  intro hc
  obtain ⟨P,hp⟩ := must_leave_field hc
  exact hp (hs.mem P)

/-- The diagonal version allows arbitrary homogeneous vectors and any
number of coordinates, independently of whether the points lie on a conic. -/
theorem no_harmonic_diagonal {ι : Type*} (v : P256.E.Point → ι → ℂ)
    (hk : ∀ P i, v P i ∈ H) (hn : ∀ P, v P ≠ 0)
    (sep : ∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q)
    (b : ι → ℂ)
    (step : ∀ P, ∃ t : ℂ, t ≠ 0 ∧ ∀ i, b i * v P i = t * v ((2 : ℕ) • P) i) :
    False :=
  no_diagonal_double H H_no_two v hk hn sep b step

#print axioms native_phases
#print axioms abstract_chart
#print axioms harmonic_no_double
#print axioms must_leave_field
#print axioms FiniteHarmonics.mem
#print axioms no_finite_harmonic_scalar_chart
#print axioms no_harmonic_diagonal

end CompactDualSpectrum.Direct

import PrimeFamilyLinear
import PrimeTowerOrbit
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The full congruence orbit is a linear plane in different coordinates

At modulus 3^(r+1), a change of frame depends on precisely two parameters
modulo 3^r. We work with D = 2C + I in the integral basis (1,δ).
Transposition allows us to reuse the upper-right unit convention of
Tower.orbit_card. The equivariance statement is in the original basis.
-/

noncomputable section
namespace CompactDualSpectrum.GridComparison.P256.Hesse.Family

open Tower (R red Orbit)
open scoped Matrix

variable {r : ℕ}

private theorem unit_red {x : R r} (h : red r x ≠ 0) : IsUnit x := by
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast] at h
  exact (ZMod.isUnit_iff_coprime a _).mpr
    ((Nat.prime_three.coprime_iff_not_dvd.mpr (mt (ZMod.natCast_eq_zero_iff a 3).mpr h)).symm.pow_right _)

theorem frame_det (a b : R r) : IsUnit (G a b).det := by
  rw [G_det]
  apply unit_red
  rw [den, map_sub, map_one, map_mul, map_ofNat, show (3:ZMod 3) = 0 by decide,
    zero_mul, sub_zero]
  exact one_ne_zero

def point (a b : R r) := G a b * D (R r) * (G a b)⁻¹

theorem point_mul (a b : R r) : point a b * G a b = G a b * D (R r) := by
  rw [point, mul_assoc, Matrix.nonsing_inv_mul _ (frame_det a b), mul_one]

theorem point_equivariant {a b c d x y : R r} (hu : IsUnit (qNorm x y))
    (ha : qNorm x y * c = actionA x y a b)
    (hb : qNorm x y * d = actionB x y a b) :
    P x y * point a b = point c d * P x y := by
  have hg := G_equivariant hu ha hb
  apply ((Matrix.isUnit_iff_isUnit_det _).mpr (frame_det a b)).mul_right_cancel
  rw [mul_assoc, point_mul, ← mul_assoc, hg, mul_assoc, P_commutes, ← mul_assoc,
    mul_assoc (point c d), hg, ← mul_assoc, point_mul]

/-- The two entries that detect equality of points are visible in the
first column of this commutator. -/
theorem relative_frame {K : Type*} [CommRing K] (a b c d : K) :
    (G c d).adjugate * G a b * D K - D K * ((G c d).adjugate * G a b) =
      (6:K) • P (a-c) (b-d) * S K := by
  rw [G_adj]
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;> simp [G, D, P, S] <;> ring

private theorem adj_point (c d : R r) :
    (G c d).adjugate * point c d = D (R r) * (G c d).adjugate := by
  apply ((Matrix.isUnit_iff_isUnit_det _).mpr (frame_det c d)).mul_right_cancel
  rw [mul_assoc, point_mul, ← mul_assoc, Matrix.adjugate_mul, mul_assoc, Matrix.adjugate_mul]
  simp

def dropDigit (r : ℕ) : R r →+* ZMod (3^r) :=
  ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ r)) _

theorem six_zero (x : R r) : 6*x = 0 ↔ dropDigit r x = 0 := by
  have h2 : IsUnit (2 : R r) := unit_red (by rw [map_ofNat]; decide)
  rw [show (6:R r) = 2*3 by norm_num, mul_assoc,
    show 2*(3*x) = 0 ↔ 3*x = 0 by simpa using (h2.mul_right_inj (b := 3*x) (c := 0))]
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast]
  have he : 3*(a:R r) = ((3*a:ℤ) : R r) := by push_cast; rfl
  rw [he, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [pow_succ']
  exact ⟨Int.dvd_of_mul_dvd_mul_left (by decide), fun h => mul_dvd_mul_left 3 h⟩

theorem point_eq_iff (a b c d : R r) :
    point a b = point c d ↔
    dropDigit r a = dropDigit r c ∧ dropDigit r b = dropDigit r d := by
  have hl : IsUnit (G c d).adjugate := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_adjugate]
    exact (frame_det c d).pow _
  have hr := (Matrix.isUnit_iff_isUnit_det _).mpr (frame_det a b)
  rw [← hl.mul_right_inj, ← hr.mul_left_inj, mul_assoc, point_mul, adj_point,
    ← mul_assoc, mul_assoc (D (R r)), ← sub_eq_zero, relative_frame]
  rw [← sub_eq_zero (a := dropDigit r a), ← sub_eq_zero (a := dropDigit r b),
    ← map_sub, ← map_sub, ← six_zero, ← six_zero]
  constructor
  · intro he
    have h₁ := congrArg (fun X : Mat (R r) => X 0 0) he
    have h₂ := congrArg (fun X : Mat (R r) => X 1 0) he
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] at h₁ h₂
    simpa [P,S] using And.intro h₁ h₂
  · rintro ⟨ha,hb⟩
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp [P,S,ha,hb]
    linear_combination 3*hb

private theorem base_unit (r : ℕ) :
    red r ((D (R r))ᵀ 0 1) ≠ 0 := by simp [D]

private theorem reduced_point (a b : R r) :
    (red r).mapMatrix (point a b) = (red r).mapMatrix (D (R r)) := by
  have hg := (Matrix.isUnit_iff_isUnit_det _).mpr (frame_det a b)
  apply (hg.map (red r).mapMatrix).mul_right_cancel
  rw [← map_mul, point_mul, map_mul]
  change (G a b).map (red r) * (D (R r)).map (red r) =
      (D (R r)).map (red r) * (G a b).map (red r)
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
  fin_cases i <;> fin_cases j <;>
    simp [G,D,map_ofNat, show (3:ZMod 3) = 0 by decide]

def parameterPoint (a b : R r) : Orbit (D (R r))ᵀ := by
  refine ⟨(point a b)ᵀ, (Tower.orbit_iff _ _ (base_unit r)).mpr ⟨?_,?_,?_⟩⟩
  · exact congrArg Matrix.transpose (reduced_point a b)
  · rw [Matrix.trace_transpose, Matrix.trace_transpose, point, Matrix.trace_mul_comm,
      ← mul_assoc, Matrix.nonsing_inv_mul _ (frame_det a b), one_mul]
  · apply (frame_det a b).mul_right_cancel
    rw [Matrix.det_transpose, Matrix.det_transpose, ← Matrix.det_mul, point_mul,
      Matrix.det_mul, mul_comm]

abbrev Coord (r : ℕ) := ZMod (3^r)

def representative (x : Coord r) : R r := x.val

theorem rep_drop (x : Coord r) : dropDigit r (representative x) = x := by
  rw [representative, map_natCast, ZMod.natCast_zmod_val]

def chart (r : ℕ) (w : Coord r × Coord r) : Orbit (D (R r))ᵀ :=
  parameterPoint (representative w.1) (representative w.2)

theorem chart_injective (r : ℕ) : Function.Injective (chart r) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have he : point (representative a) (representative b) =
      point (representative c) (representative d) :=
    congrArg (fun M : Orbit (D (R r))ᵀ => M.valᵀ) h
  rw [point_eq_iff, rep_drop, rep_drop, rep_drop, rep_drop] at he
  exact Prod.ext he.1 he.2

/-- No missing or duplicated operators, including over the base level r=0. -/
theorem chart_bijective (r : ℕ) : Function.Bijective (chart r) := by
  have hcard := Tower.orbit_card _ (base_unit r)
  letI : Finite (Orbit (D (R r))ᵀ) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨chart_injective r, ?_⟩
  rw [hcard, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card, ← mul_pow]
  rfl

/-- Frobenius transports any parameter pair by the stated linear law
in the smaller ring, even when its chosen representatives differ. -/
theorem chart_action (x y : R r) (hu : IsUnit (qNorm x y)) (a b c d : R r)
    (ha : dropDigit r (qNorm x y * c) = dropDigit r (actionA x y a b))
    (hb : dropDigit r (qNorm x y * d) = dropDigit r (actionB x y a b)) :
    P x y * point a b = point c d * P x y := by
  obtain ⟨k,hk⟩ := hu.exists_right_inv
  let u := k * actionA x y a b
  let v := k * actionB x y a b
  have he : qNorm x y * u = actionA x y a b := by unfold u; rw [← mul_assoc, hk, one_mul]
  have hf : qNorm x y * v = actionB x y a b := by unfold v; rw [← mul_assoc, hk, one_mul]
  have hv := hu.map (dropDigit r)
  rw [← he, map_mul, map_mul, hv.mul_right_inj] at ha
  rw [← hf, map_mul, map_mul, hv.mul_right_inj] at hb
  rw [(point_eq_iff _ _ _ _).mpr ⟨ha,hb⟩]
  exact point_equivariant hu he hf

end CompactDualSpectrum.GridComparison.P256.Hesse.Family

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.frame_det
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.point_mul
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.point_equivariant
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.relative_frame
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.six_zero
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.point_eq_iff
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.rep_drop
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.chart_injective
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.chart_bijective
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Family.chart_action


import PrimeSeventyCubic
import PrimeSeventyHolomorphic
import PrimeThreeExample

/-!
# Simultaneous placement of the finite point set on the lifted cubic and in the ball

The affine chart is Y ≠ 0, ordered as [Y:X:Z] in the compact-dual notation.
The actual Weierstrass coordinates are [X:Y:Z]. A square root over the reals
chooses a new ordinate for each integral abscissa. Its sign is that of the
signed compact response. This construction uses no field embedding.
-/
noncomputable section
namespace CompactDualSpectrum.Seventy

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Direct (raw signed amplitude)
open CompactDualSpectrum.PrimeChart (Tangent normalizedCompactKernel)

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

def rad (x : ℕ) : ℝ := (x : ℝ)^3 - 3*x + bR

theorem rad_bound (x : ℕ) : (x : ℝ)^2 + 1 < rad x := by
  have hb : (20 : ℝ) < bR := by norm_num [bR]
  unfold rad
  have hx : 0 ≤ (x : ℝ) := Nat.cast_nonneg _
  by_cases h : (x : ℝ) ≤ 3
  · nlinarith [mul_nonneg hx (sq_nonneg (x : ℝ))]
  · have h1 : 0 ≤ (x : ℝ) - 3 := by linarith
    nlinarith [mul_nonneg h1 (sq_nonneg (x : ℝ)), mul_nonneg h1 hx]

theorem rad_pos (x : ℕ) : 0 < rad x := by
  nlinarith [rad_bound x, sq_nonneg (x : ℝ)]

def abscissa (P : P256.E.Point) : ℕ := ((raw P).getD (0,0)).1
def ordinate (P : P256.E.Point) : ℝ :=
  (signed 2 (raw P) : ℝ) / (amplitude 2 (abscissa P) : ℝ) * Real.sqrt (rad (abscissa P))

theorem ordinate_sq (P : P256.E.Point) (h : P ≠ 0) :
    ordinate P ^ 2 = rad (abscissa P) := by
  have hp : 0 < (amplitude 2 (abscissa P) : ℝ) := by
    exact_mod_cast Direct.amplitude_pos 2 (abscissa P)
  have he : (signed 2 (raw P) : ℝ)^2 = (amplitude 2 (abscissa P) : ℝ)^2 := by
    cases P with
    | zero => exact (h rfl).elim
    | some x y _ =>
      simp only [abscissa,raw,signed,Option.getD_some]
      split <;> simp
  rw [ordinate, mul_pow, div_pow, he, div_self (pow_ne_zero _ hp.ne'),
    one_mul, Real.sq_sqrt (rad_pos _).le]

theorem ordinate_ne {P : P256.E.Point} (hp : P ≠ 0) : ordinate P ≠ 0 := by
  have h := ordinate_sq P hp
  intro he
  rw [he,zero_pow (by decide : 2 ≠ 0)] at h
  exact (rad_pos _).ne h

theorem ordinate_zero : ordinate 0 = 0 := by simp [ordinate,raw,signed]

theorem abscissa_neg (P : P256.E.Point) : abscissa (-P) = abscissa P := by
  cases P <;> rfl

theorem ordinate_neg (P : P256.E.Point) : ordinate (-P) = -ordinate P := by
  simp [ordinate, abscissa_neg, Direct.signed_neg, neg_div]

theorem recover_signed (P : P256.E.Point) :
    ordinate P / Real.sqrt (rad (abscissa P)) * (amplitude 2 (abscissa P) : ℝ) =
      (signed 2 (raw P) : ℝ) := by
  have hp : 0 < (amplitude 2 (abscissa P) : ℝ) := by
    exact_mod_cast Direct.amplitude_pos 2 (abscissa P)
  rw [ordinate, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (rad_pos _)).ne',
    div_mul_cancel₀ _ hp.ne']

def placement (P : P256.E.Point) : Tangent :=
  (↑((abscissa P : ℝ) / ordinate P), ↑((ordinate P)⁻¹))

theorem placement_zero : placement 0 = (0,0) := by simp [placement,ordinate_zero]

theorem placement_neg (P : P256.E.Point) : placement (-P) = -(placement P) := by
  simp [placement, abscissa_neg, ordinate_neg, div_neg, inv_neg]

theorem placement_injective : Function.Injective placement := by
  intro P Q he
  have hy : ordinate P = ordinate Q :=
    inv_injective (Complex.ofReal_injective (congrArg Prod.snd he))
  by_cases h : ordinate Q = 0
  · have hp : P = 0 := by_contra fun hn => ordinate_ne hn (hy.trans h)
    have hq : Q = 0 := by_contra fun hn => ordinate_ne hn h
    exact hp.trans hq.symm
  have he' : (abscissa P : ℝ) / ordinate P = (abscissa Q : ℝ) / ordinate Q :=
    Complex.ofReal_injective (congrArg Prod.fst he)
  rw [hy] at he'
  have hx : abscissa P = abscissa Q :=
    Nat.cast_injective (R := ℝ) ((div_left_inj' h).mp he')
  apply Direct.signed_injective 2
  apply Rat.cast_injective (α := ℝ)
  rw [← recover_signed, ← recover_signed, hx, hy]

theorem placement_radius (P : P256.E.Point) :
    Complex.normSq (placement P).1 + Complex.normSq (placement P).2 =
      ((abscissa P : ℝ)^2 + 1) / (ordinate P)^2 := by
  simp only [placement, Complex.normSq_ofReal, ← sq, div_pow, inv_pow, add_div, one_div]

theorem placement_inside (P : P256.E.Point) :
    Complex.normSq (placement P).1 + Complex.normSq (placement P).2 < 1 := by
  by_cases hp : P = 0
  · simp [hp, placement_zero]
  rw [placement_radius, ordinate_sq P hp, div_lt_one (rad_pos _)]
  exact rad_bound _

def ballPoint (P : P256.E.Point) : ComplexBall := ⟨placement P, placement_inside P⟩

theorem ball_injective : Function.Injective ballPoint :=
  fun _ _ he => placement_injective (congrArg Subtype.val he)

theorem placement_cubic (P : P256.E.Point) :
    cubic (placement P).1 1 (placement P).2 = 0 := by
  by_cases hp : P = 0
  · simp [hp, placement_zero, cubic]
  have hr : (ordinate P : ℂ)^2 = (abscissa P : ℂ)^3 - 3 * (abscissa P : ℂ) + bR := by
    have hh := congrArg Complex.ofReal (ordinate_sq P hp)
    simpa only [rad, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_intCast, Complex.ofReal_ofNat] using hh
  have hn : (ordinate P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ordinate_ne hp)
  have hc : cubic (abscissa P) (ordinate P) 1 = 0 := by
    unfold cubic
    rw [hr]
    ring
  have he := cubic_scale (ordinate P : ℂ)⁻¹ (abscissa P) (ordinate P) 1
  rw [inv_mul_cancel₀ hn, mul_one, hc, mul_zero] at he
  simp only [placement, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_inv,
    div_eq_mul_inv, mul_comm] at he ⊢
  exact he

/-- Projective point in Weierstrass coordinate order, with Y normalized to one. -/
def compactPoint (P : P256.E.Point) : Projectivization ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ ![(placement P).1, 1, (placement P).2] (by
    intro h
    exact one_ne_zero (show (1 : ℂ) = 0 from congrFun h 1))

theorem compact_injective : Function.Injective compactPoint := by
  intro P Q he
  rw [compactPoint,compactPoint,Projectivization.mk_eq_mk_iff'] at he
  obtain ⟨s,hs⟩ := he
  have h1 : s * 1 = (1 : ℂ) := congrFun hs 1
  rw [mul_one] at h1
  rw [h1, one_smul] at hs
  exact placement_injective (Prod.ext (congrFun hs.symm 0) (congrFun hs.symm 2))

theorem compact_identity : compactPoint 0 =
    Projectivization.mk ℂ ![0,1,0] (by
      intro h
      exact one_ne_zero (show (1 : ℂ) = 0 from congrFun h 1)) := by
  simp [compactPoint,placement_zero]

#print axioms rad_bound
#print axioms ordinate_sq
#print axioms placement_neg
#print axioms placement_cubic
#print axioms placement_inside
#print axioms ball_injective
#print axioms compact_injective
#print axioms compact_identity

end CompactDualSpectrum.Seventy


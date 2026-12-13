import PrimeK3Pencil
import PrimeK3Fibres

/-!
# The companion is the Hessian, and all slopes are in the Hesse pencil

The Hessian here is the determinant of half the matrix of second partials.
The factor 1/8 fixes the pencil parameter. We compare the binary quartic
invariants of the chord discriminant with the Weierstrass coefficients in
Anema, Top and Tuijp, Proposition 5.1. The identification of a genus-one
quartic's Jacobian and the geometric torsion theorem are external inputs.
-/

noncomputable section
namespace CompactDualSpectrum.GridComparison.P256.K3Hesse

open K3 K3Pencil

variable {K : Type*} [Field K]

def cubic (b X Y Z : K) : K := Y^2*Z - X^3 + 3*X*Z^2 - b*Z^3

def hess (b X Y Z : K) : K :=
  -9*X^2*Z + 9*b*X*Z^2 + 3*X*Y^2 - 9*Z^3

def companionForm (b U V W : K) : K :=
  V^2*W - U^3 - b*U^2*W - U*W^2

theorem hess_det (b X Y Z : K) :
    (-3*X)*(Z*(3*X-3*b*Z)-Y^2) - Z*(3*Z)^2 = hess b X Y Z := by
  unfold hess
  ring

/-- A projective linear change sending the two origins to one another. -/
theorem companion_hessian (b U V W s : K) (hs : s^2 = -3) :
    hess b (-W) (s*V) U = 9*companionForm b U V W := by
  unfold hess companionForm
  rw [mul_pow, hs]
  ring

theorem common_flex (b x y : K) (he : cubic b x y 1 = 0) :
    hess b x y 1 = 3*x^4 - 18*x^2 + 12*b*x - 9 := by
  unfold cubic at he
  unfold hess
  linear_combination 3*x*he

def coeff3 (m : K) : K := -4*m^3
def coeff2 (b m : K) : K := 90*m^2+54*b
def coeff1 (b m : K) : K := 12*m^5+36*b*m^3+216*m
def coeff0 (b m : K) : K := 4*b*m^6+9*m^4+54*b*m^2+108-27*b^2

theorem quartic (b m c : K) :
    (chord b m c).discr = -27*c^4 + coeff3 m*c^3 + coeff2 b m*c^2 +
      coeff1 b m*c + coeff0 b m := by
  unfold chord Cubic.discr coeff3 coeff2 coeff1 coeff0
  ring

def invI (a b c d e : K) := 12*a*e - 3*b*d + c^2
def invJ (a b c d e : K) :=
  72*a*c*e + 9*b*c*d - 27*a*d^2 - 27*b^2*e - 2*c^3

def slopeI (b m : K) := invI (-27) (coeff3 m) (coeff2 b m) (coeff1 b m) (coeff0 b m)
def slopeJ (b m : K) := invJ (-27) (coeff3 m) (coeff2 b m) (coeff1 b m) (coeff0 b m)

/-- Weierstrass coefficients of tF+H, specialized to A = −3. -/
def hesseA (b t : K) : K :=
  -3*t^4 - 18*b*t^3 - 162*t^2 - 162*b*t + 729 - 243*b^2
def hesseB (b t : K) : K :=
  b*t^6 + 36*t^5 + 135*b*t^4 + 270*b^2*t^3 + 1215*b*t^2 +
    (8748 - 1458*b^2)*t + 6561*b - 1458*b^3

theorem invariants (b m : K) :
    slopeI b m = -48*hesseA b (-m^2) ∧
    slopeJ b m = -1728*hesseB b (-m^2) := by
  constructor
  · unfold slopeI invI coeff3 coeff2 coeff1 coeff0 hesseA
    ring
  · unfold slopeJ invJ coeff3 coeff2 coeff1 coeff0 hesseB
    ring

def hesseDisc (b t : K) := -16*(4*(hesseA b t)^3 + 27*(hesseB b t)^2)

set_option maxHeartbeats 1200000 in
theorem disc_factor (b m : K) :
    hesseDisc b (-m^2) = (minusThreeCurve b).Δ * (badSlope b m)^3 := by
  rw [minusThree_discriminant]
  unfold hesseDisc hesseA hesseB badSlope
  ring

theorem quartic_disc (b m : K) :
    4*(slopeI b m)^3 - (slopeJ b m)^2 =
      27*256*(minusThreeCurve b).Δ*(badSlope b m)^3 := by
  rw [(invariants b m).1, (invariants b m).2, mul_assoc (27*256 : K), ← disc_factor]
  unfold hesseDisc
  ring

/-- The leading terms in the vertical chart give the original cubic. -/
theorem vertical_chart (b x s : K) (hs : s ≠ 0) :
    s^6*(chord b s⁻¹ (-x/s)).discr =
      4*(x^3-3*x+b) + s^2*(-27*x^4+90*x^2-36*b*x+9) +
      s^4*(54*b*x^2-216*x+54*b) + s^6*(108-27*b^2) := by
  rw [quartic]
  unfold coeff3 coeff2 coeff1 coeff0
  field_simp
  ring

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- The projective change of variables exists over the coordinate field.
This uses the field prime pR, independently of the group order nR. -/
theorem p256_hessian_change :
    ∃ s : F, s ≠ 0 ∧ s^2 = -3 ∧ ∀ U V W : F,
      hess (bR : F) (-W) (s*V) U = 9*companionForm (bR : F) U V W := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd : 3 ∣ Fintype.card (ZMod pR)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime p256_field_prime]
    decide +kernel
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card 3 hd
  have ho : orderOf (u : F) = 3 := orderOf_units.trans hu
  have h₁ : (u : F) ≠ 1 := by
    intro he
    rw [he, orderOf_one] at ho
    exact (by decide : (1:ℕ) ≠ 3) ho
  have h₃ : (u : F)^3 = 1 := by rw [← ho, pow_orderOf_eq_one]
  have hζ : (u : F)^2 + u + 1 = 0 :=
    (mul_eq_zero.mp (show ((u : F)-1)*((u:F)^2+u+1) = 0 by
      linear_combination h₃)).resolve_left (sub_ne_zero.mpr h₁)
  have hs := orientation_square hζ
  refine ⟨_,?_,hs,fun U V W => companion_hessian _ _ _ _ _ hs⟩
  intro he
  rw [he, zero_pow (by decide : 2 ≠ 0)] at hs
  exact (by decide +kernel : (0:F) ≠ -3) hs

theorem p256_good_fibres (hc : Nat.card E.Point = nR) (m : F) :
    hesseDisc (bR : F) (-m^2) ≠ 0 ∧
    4*(slopeI (bR : F) m)^3 - (slopeJ (bR : F) m)^2 ≠ 0 := by
  have hΔ : E.Δ ≠ 0 := by rw [E, minusThree_discriminant]; decide +kernel
  have hm := pow_ne_zero 3 (p256_no_bad_slope hc m)
  rw [disc_factor, quartic_disc]
  exact ⟨mul_ne_zero hΔ hm, mul_ne_zero (mul_ne_zero (by decide +kernel) hΔ) hm⟩

end CompactDualSpectrum.GridComparison.P256.K3Hesse
end

#print axioms CompactDualSpectrum.GridComparison.P256.K3Hesse.hess_det
#print axioms CompactDualSpectrum.GridComparison.P256.K3Hesse.companion_hessian
#print axioms CompactDualSpectrum.GridComparison.P256.K3Hesse.common_flex
#print axioms CompactDualSpectrum.GridComparison.P256.K3Hesse.quartic
#print axioms CompactDualSpectrum.GridComparison.P256.K3Hesse.invariants
#print axioms CompactDualSpectrum.GridComparison.P256.K3Hesse.disc_factor
#print axioms CompactDualSpectrum.GridComparison.P256.K3Hesse.quartic_disc
#print axioms CompactDualSpectrum.GridComparison.P256.K3Hesse.vertical_chart
#print axioms CompactDualSpectrum.GridComparison.P256.K3Hesse.p256_hessian_change
#print axioms CompactDualSpectrum.GridComparison.P256.K3Hesse.p256_good_fibres

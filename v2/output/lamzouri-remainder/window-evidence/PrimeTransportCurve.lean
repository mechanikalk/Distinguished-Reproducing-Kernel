import PrimeTransportLaw
import PrimeEndomorphismP256
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Transport of elliptic addition through a projective coordinate

The affine coordinate packs the two canonical representatives as base-`p`
digits before casting the resulting natural number into the 3-adic field.
This is a set map. It uses both coordinates, including the sign of the
ordinate. The extra point `none` represents the elliptic identity.
-/

noncomputable section

namespace CompactDualSpectrum.Transport

variable {p : ℕ} (W : WeierstrassCurve.Affine (ZMod p))

/-- Pack a nonsingular point into the 3-adic projective line. -/
def curveCode : W.Point → Option ℚ_[3]
  | .zero => none
  | .some x y _ => some ↑(x.val + p * y.val)

@[simp] theorem curveCode_zero : curveCode W 0 = none := rfl

@[simp] theorem curveCode_some (x y : ZMod p) (h : W.Nonsingular x y) :
    curveCode W (.some x y h) = some ↑(x.val + p * y.val) := rfl

/-- Taking the remainder and quotient recovers both digits before the cast. -/
theorem curveCode_injective [NeZero p] : Function.Injective (curveCode W) := by
  rintro (_ | ⟨x, y, hxy⟩) (_ | ⟨u, v, huv⟩) he
  · rfl
  · contradiction
  · contradiction
  have hd : x.val + p * y.val = u.val + p * v.val := Nat.cast_inj.mp (Option.some.inj he)
  have hx := congrArg (· % p) hd
  have hy := congrArg (· / p) hd
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.val_lt,
    Nat.mod_eq_of_lt u.val_lt] at hx
  simp only [Nat.add_mul_div_left _ _ (NeZero.pos p), Nat.div_eq_of_lt x.val_lt,
    Nat.div_eq_of_lt u.val_lt, zero_add] at hy
  cases ZMod.val_injective p hx
  cases ZMod.val_injective p hy
  rfl

variable {X : Type*} (q : Option ℚ_[3] → X) (hq : Function.Injective q)

/-- Transport the point group through any further injective coordinate change. -/
theorem curve_law [Fact p.Prime] :
    letI := law (q ∘ curveCode W) (hq.comp (curveCode_injective W))
    let e := transportEquiv (q ∘ curveCode W) (hq.comp (curveCode_injective W))
    (∀ P, (e P).val = q (curveCode W P)) ∧ e 0 = 0 ∧
      (∀ P Q, e (P + Q) = e P + e Q) ∧ (∀ P, e (-P) = -e P) ∧
      (∀ (k : ℕ) P, e (k • P) = k • e P) ∧ (∀ (k : ℤ) P, e (k • P) = k • e P) :=
  transported_law (q ∘ curveCode W) (hq.comp (curveCode_injective W))

open CompactDualSpectrum.GridComparison

local instance : Fact pR.Prime := ⟨p256_field_prime⟩

/-- P-256 with the project's proved field primality and Mathlib's point law.
No order or generation hypothesis is required. -/
theorem p256_law :
    letI := law (q ∘ curveCode P256.E) (hq.comp (curveCode_injective P256.E))
    let e := transportEquiv (q ∘ curveCode P256.E) (hq.comp (curveCode_injective P256.E))
    (∀ P, (e P).val = q (curveCode P256.E P)) ∧ e 0 = 0 ∧
      (∀ P Q, e (P + Q) = e P + e Q) ∧ (∀ P, e (-P) = -e P) ∧
      (∀ (k : ℕ) P, e (k • P) = k • e P) ∧ (∀ (k : ℤ) P, e (k • P) = k • e P) :=
  curve_law P256.E q hq

#print axioms curveCode_injective
#print axioms curve_law
#print axioms p256_law

end CompactDualSpectrum.Transport

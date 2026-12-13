import PrimeJacobianRows

/-!
# Classification of the finite actions through arbitrary surjective projections

A function on the target is forced to be additive by descent. We do not
require that it was originally presented by a scalar, a row, or a polynomial.
-/

namespace CompactDualSpectrum.GridComparison.P256

variable {J A B : Type*} [AddCommGroup J] [AddCommGroup A] [AddCommGroup B]
  {H : JacobianPairing J A} (C : H.Companion B)

private theorem scalar_of_descent (q : J →+ A) (hq : Function.Surjective q)
    (R : J →+ J) (f : A → A) (hf : ∀ z, q (R z) = f (q z))
    (G : A) (hG : ∀ x : A, ∃ a : ℤ, x = a • G) :
    ∃ r : ℤ, ∀ x, f x = r • x := by
  let L : A →+ A := {
    toFun := f
    map_zero' := by simpa using (hf 0).symm
    map_add' := by
      intro x y
      obtain ⟨u,rfl⟩ := hq x
      obtain ⟨v,rfl⟩ := hq y
      rw [← map_add, ← hf, map_add, map_add, hf, hf] }
  obtain ⟨r,hr⟩ := hG (L G)
  refine ⟨r, fun x => ?_⟩
  obtain ⟨k,rfl⟩ := hG x
  change L (k • G) = _
  rw [map_zsmul, hr]
  module

private theorem scalar_congruence {G : A} (hord : addOrderOf G = nR)
    {a b : ℤ} (he : a • G = b • G) : (a : ZMod nR) = (b : ZMod nR) := by
  have h : (a-b) • G = 0 := by rw [sub_smul, he, sub_self]
  have hd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr h
  rw [hord, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero] at hd
  exact hd

include C in
/-- Every function induced on the rational point group by a surjective
additive projection has one of the two scalar eigenvalues. The whole row
is determined up to multiplication by a nonzero scalar modulo n. -/
theorem classify_finite_descent (hn : nR.Prime) (hc : Nat.card A = nR)
    (he : Even (Nat.card B)) (hh : ((Nat.card B:ℤ) - ((pR:ℤ)+1))^2 ≤ 4*(pR:ℤ))
    (G : A) (hord : addOrderOf G = nR) (hG : ∀ x : A, ∃ a : ℤ, x = a • G)
    (q : J →+ A) (hq : Function.Surjective q) (f : A → A)
    (hf : ∀ z, q (H.R z) = f (q z)) :
    ∃ a b r : ℤ, q = H.project a b ∧ (a : ZMod nR) ≠ 0 ∧
      (b : ZMod nR) = -(r : ZMod nR)*a ∧
      (r : ZMod nR)^2 + (r : ZMod nR) + 1 = 0 ∧ ∀ x, f x = r • x := by
  letI : Fact nR.Prime := ⟨hn⟩
  obtain ⟨r,hr⟩ := scalar_of_descent q hq H.R f hf G hG
  obtain ⟨a,b,rfl⟩ := all_finite_projections C hn hc he hh G hG q
  have hrow (x y : A) : (-b) • x + (a-b) • y = r • (a • x + b • y) := by
    obtain ⟨z,hz⟩ := pair_surjective H hc (x,y)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hz
    have e := hf z
    rw [hr, H.project_rotate] at e
    exact e
  have h₁ : (-b) • G = (r*a) • G := by simpa [mul_smul] using hrow G 0
  have h₂ : (a-b) • G = (r*b) • G := by simpa [mul_smul] using hrow 0 G
  have e₁ := scalar_congruence hord h₁
  have e₂ := scalar_congruence hord h₂
  push_cast at e₁ e₂
  have eb : (b : ZMod nR) = -(r : ZMod nR)*a := by linear_combination -e₁
  have ha : (a : ZMod nR) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at eb
    have kill (m : ℤ) (hm : (m : ZMod nR) = 0) (x : A) : m • x = 0 := by
      obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m nR).mp hm
      rw [hk, mul_comm, mul_smul, ← hc, natCast_zsmul, card_nsmul_eq_zero', smul_zero]
    obtain ⟨z,hz'⟩ := hq G
    change a • H.q₀ z + b • H.q₁ z = G at hz'
    rw [kill a hz, kill b eb, zero_add] at hz'
    rw [← hz', addOrderOf_zero] at hord
    exact hn.ne_one hord.symm
  refine ⟨a,b,r,rfl,ha,eb,?_,hr⟩
  apply (mul_eq_zero.mp (show (a : ZMod nR) * ((r : ZMod nR)^2 + r + 1) = 0 from ?_)).resolve_left ha
  linear_combination e₂ - ((r : ZMod nR) + 1)*e₁

end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.classify_finite_descent

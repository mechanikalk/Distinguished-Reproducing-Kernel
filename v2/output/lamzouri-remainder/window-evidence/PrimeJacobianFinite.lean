import PrimeJacobianScalars
import PrimeJacobianCompression
import PrimeJacobianProjection
import PrimeJacobianSandwich

/-!
# What changes when only the finite group of rational points is used?

The scalar field is ℤ/nℤ. The point-group cardinality and the primeness
of the published n are inputs, distinct from the coordinate field prime.
The group identities do not assert an identity of geometric morphisms.
-/

namespace CompactDualSpectrum.GridComparison.P256

open JacobianProjection

/-- For nonzero rows, the two eigenvalues determine the two projective
directions. Coefficients are in the scalar field of the finite point group. -/
theorem finite_rows [hn : Fact nR.Prime] :
    ∃ c d : ZMod nR, c ≠ d ∧ c ≠ 1 ∧ d ≠ 1 ∧ c^3=1 ∧ d^3=1 ∧
      ∀ a b r : ZMod nR, (a ≠ 0 ∨ b ≠ 0) →
        (Intertwines a b r ↔ b = -r*a ∧ (r=c ∨ r=d)) := by
  obtain ⟨c,d,hcd,hc,hd,hc3,hd3,hh⟩ := two_scalar_roots hn.out
  refine ⟨c,d,hcd,hc,hd,hc3,hd3,?_⟩
  intro a b r h
  rw [row_criterion h, hh]

section Pair

variable {J A : Type*} [AddCommGroup J] [AddCommGroup A] (H : JacobianPairing J A)

/-- The exact discrepancy between the two composites, prior to any
reduction by the group order. -/
theorem projection_defect (r : ℤ) (z : J) :
    H.project 1 (-r) (H.R z) - r • H.project 1 (-r) z =
      (r^2+r+1) • H.q₁ z := by
  rw [H.project_rotate]
  unfold JacobianPairing.project
  simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply]
  module

private theorem killed_by_order (hc : Nat.card A = nR) (a : A) : (nR:ℤ) • a = 0 := by
  rw [← hc, natCast_zsmul, card_nsmul_eq_zero']

/-- The pair map already reaches both independent copies on the finite
point group. This does not assume a choice of inverse isogeny. -/
theorem pair_surjective (hc : Nat.card A = nR) :
    Function.Surjective (fun z => (H.q₀ z,H.q₁ z)) := by
  let k : ℤ := ((2*(nR:ℤ)+1)/3)
  have hk : 3*k = 2*(nR:ℤ)+1 := by unfold k; decide +kernel
  have h3 (a : A) : (3*k) • a = a := by
    rw [hk, add_smul, mul_smul, killed_by_order hc, smul_zero, zero_add, one_smul]
  rintro ⟨x,y⟩
  refine ⟨H.lift (2*k) k x + H.lift k (2*k) y, ?_⟩
  simp only [JacobianPairing.lift, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
    map_add, map_zsmul, H.g₀₀, H.g₀₁, H.g₁₀, H.g₁₁]
  refine Prod.ext ?_ ?_
  · dsimp
    exact Eq.trans (show _ = (3*k) • x by module) (h3 x)
  · dsimp
    exact Eq.trans (show _ = (3*k) • y by module) (h3 y)

/-- Every integer lift of a scalar root acts as a rotation eigenvalue
after restriction to the rational point group. -/
theorem finite_projection (hc : Nat.card A = nR) (r : ℤ)
    (hr : (r : ZMod nR)^2+(r : ZMod nR)+1 = 0) :
    Function.Surjective (H.project 1 (-r)) ∧
    ∀ z, H.project 1 (-r) (H.R z) = r • H.project 1 (-r) z := by
  constructor
  · intro x
    obtain ⟨z,hz⟩ := pair_surjective H hc (x,0)
    obtain ⟨hx,hy⟩ := Prod.mk.inj hz
    exact ⟨z, by simp [JacobianPairing.project, hx, hy]⟩
  · intro z
    have hd : (nR:ℤ) ∣ r^2+r+1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact hr
    obtain ⟨k,hk⟩ := hd
    rw [← sub_eq_zero, projection_defect, hk, mul_comm, mul_smul, killed_by_order hc, smul_zero]

/-- On an element of the stated order, descent forces exactly this
congruence. The oriented pair reaches (0,x) by the previous lemma. -/
theorem finite_projection_iff (hc : Nat.card A = nR) {x : A} (hx : addOrderOf x = nR)
    (r : ℤ) :
    (∀ z, H.project 1 (-r) (H.R z) = r • H.project 1 (-r) z) ↔
      (r : ZMod nR)^2+(r : ZMod nR)+1 = 0 := by
  refine ⟨?_, fun hr => (finite_projection H hc r hr).2⟩
  intro h
  obtain ⟨z,hz⟩ := pair_surjective H hc (0,x)
  have hd := projection_defect H r z
  rw [h, sub_self, (Prod.mk.inj hz).2] at hd
  have ht := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hd.symm
  rw [hx, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at ht
  push_cast at ht
  exact ht

end Pair

/-- The minimal noninteger matched example does not give an order-three
action even after replacing Frobenius by the identity on rational points. -/
theorem minimal_example_scalar :
    let w := -(t-1)/2
    let c : ZMod nR := ((compConst 1 0 w 1 + compPi 1 0 w 1 : ℤ) : ZMod nR)
    c^3 ≠ 1 := by decide +kernel

end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.finite_rows
#print axioms CompactDualSpectrum.GridComparison.P256.projection_defect
#print axioms CompactDualSpectrum.GridComparison.P256.pair_surjective
#print axioms CompactDualSpectrum.GridComparison.P256.finite_projection
#print axioms CompactDualSpectrum.GridComparison.P256.finite_projection_iff
#print axioms CompactDualSpectrum.GridComparison.P256.minimal_example_scalar

import PrimeJacobianFinite
import PrimeJacobianGluing

/-!
# Completeness of the finite projection analysis

The companion's order is even and satisfies Hasse's bound. The resulting
coprimality means every additive map to the cyclic P-256 group kills the
companion. The joint projection then accounts for every such map.
-/

namespace CompactDualSpectrum.GridComparison.P256

/-- No numerical point count for the companion is needed. -/
theorem companion_order_coprime (hn : nR.Prime) (m : ℕ) (he : Even m)
    (hh : ((m:ℤ) - ((pR:ℤ)+1))^2 ≤ 4*(pR:ℤ)) : Nat.Coprime nR m := by
  have hp : 4*(pR:ℤ) < (2^129:ℤ)^2 := by decide +kernel
  have hu : (pR:ℤ)+1+2^129 < 2*(nR:ℤ) := by decide +kernel
  have hl : 0 < (pR:ℤ)+1-2^129 := by decide +kernel
  have hub : (m:ℤ) - ((pR:ℤ)+1) < 2^129 := by
    by_contra! hc
    exact (hh.trans_lt hp).not_ge (pow_le_pow_left₀ (by norm_num) hc 2)
  have hlb : (pR:ℤ)+1 - (m:ℤ) < 2^129 := by
    by_contra! hc
    have haux := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 2^129) hc 2
    rw [← neg_sub, neg_sq] at haux
    exact (hh.trans_lt hp).not_ge haux
  have heq : m ≠ nR := by
    have hodd : nR % 2 = 1 := by decide +kernel
    obtain ⟨k, hk⟩ := he
    omega
  rw [hn.coprime_iff_not_dvd]
  rintro ⟨k, hk⟩
  rcases k with _ | k
  · rw [mul_zero] at hk
    omega
  rcases k with _ | k
  · exact heq (by simpa using hk)
  · have hmore : nR*2 ≤ m := hk ▸ Nat.mul_le_mul_left nR (by omega)
    omega

section Groups
variable {J A B : Type*} [AddCommGroup J] [AddCommGroup A] [AddCommGroup B]
  {H : JacobianPairing J A} (C : H.Companion B)

include C in
/-- Any additive projection on rational points has an integer row. The
hypotheses state the geometric and group-order facts used in the proof. -/
theorem all_finite_projections (hn : nR.Prime) (hc : Nat.card A = nR)
    (he : Even (Nat.card B)) (hh : ((Nat.card B:ℤ) - ((pR:ℤ)+1))^2 ≤ 4*(pR:ℤ))
    (G : A) (hG : ∀ x : A, ∃ a : ℤ, x = a • G) (q : J →+ A) :
    ∃ a b : ℤ, q = H.project a b := by
  have hcop : Nat.Coprime (Nat.card A) (Nat.card B) :=
    hc.symm ▸ companion_order_coprime hn _ he hh
  have kill (z : B) : q (C.j z) = 0 := by
    have hd := Nat.dvd_gcd (addOrderOf_dvd_natCard (q (C.j z)))
      ((addOrderOf_map_dvd (q.comp C.j) z).trans (addOrderOf_dvd_natCard z))
    rw [hcop.gcd_eq_one] at hd
    simpa only [one_nsmul] using addOrderOf_dvd_iff_nsmul_eq_zero.mp hd
  obtain ⟨z₀,h₀⟩ := pair_surjective H hc (G,0)
  obtain ⟨z₁,h₁⟩ := pair_surjective H hc (0,G)
  obtain ⟨e₀,e₁⟩ := Prod.mk.inj h₀
  obtain ⟨e₂,e₃⟩ := Prod.mk.inj h₁
  obtain ⟨a,ha⟩ := hG (q z₀)
  obtain ⟨b,hb⟩ := hG (q z₁)
  refine ⟨a,b,?_⟩
  ext z
  obtain ⟨u,hu⟩ := hG (H.q₀ z)
  obtain ⟨v,hv⟩ := hG (H.q₁ z)
  have hz : z - (u • z₀ + v • z₁) ∈ C.j.range := by
    rw [C.range_iff]
    simp [map_zsmul, e₀, e₁, e₂, e₃, hu, hv]
  obtain ⟨w, hw⟩ := hz
  have he' := kill w
  rw [hw, map_sub, map_add, map_zsmul, map_zsmul, ha, hb, sub_eq_zero] at he'
  change q z = a • H.q₀ z + b • H.q₁ z
  rw [he', hu, hv]
  module

end Groups
end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.companion_order_coprime
#print axioms CompactDualSpectrum.GridComparison.P256.all_finite_projections

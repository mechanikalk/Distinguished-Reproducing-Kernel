import PrimeEndomorphismP256

/-!
# The two Frobenius signs and the P-256 order pair

The numerical part uses the published order n and the complementary order
2(p+1)−n. The group results take their cardinality hypotheses explicitly.
They apply to any groups of these orders and do not require a choice of
generator. The interpretation of the involution as Frobenius over the
quadratic extension is a separate geometric input.
-/

namespace CompactDualSpectrum.GridComparison.P256

/-- Complementary order, obtained by reversing the sign of the trace. -/
def twistOrder : ℕ := 2 * (pR + 1) - nR

theorem two_norms :
    frobeniusNorm (-1) 1 = (nR : ℤ) ∧
    frobeniusNorm 1 1 = (twistOrder : ℤ) ∧
    (twistOrder : ℤ) - (nR : ℤ) = 2*t ∧
    nR + twistOrder = 2 * (pR + 1) := by
  decide +kernel

/-- Negating the trace reflects the norm lattice and preserves its minimum. -/
theorem twist_norm_reflection (u v : ℤ) :
    u^2 + (-t)*u*v + (pR : ℤ)*v^2 = frobeniusNorm (-u) v := by
  unfold frobeniusNorm
  ring

theorem twist_minimum :
    (∀ u v : ℤ, v ≠ 0 → (absDisc + 1) / 4 ≤ u^2 + (-t)*u*v + (pR : ℤ)*v^2) ∧
    ∃ u : ℤ, u^2 + (-t)*u*1 + (pR : ℤ)*1^2 = (absDisc + 1) / 4 := by
  constructor
  · intro u v hv
    rw [twist_norm_reflection]
    exact norm_minimum.1 _ _ hv
  · refine ⟨-(-(t - 1) / 2), ?_⟩
    rw [twist_norm_reflection, neg_neg]
    exact norm_minimum.2

theorem orders_coprime : Nat.Coprime nR twistOrder := by decide +kernel

theorem orders_odd : Odd nR ∧ Odd twistOrder := by
  exact ⟨⟨nR / 2, by decide +kernel⟩, ⟨twistOrder / 2, by decide +kernel⟩⟩

section CrossMaps

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

private theorem hom_zero_of_coprime (h : Nat.Coprime (Nat.card A) (Nat.card B))
    (f : A →+ B) : f = 0 := by
  apply AddMonoidHom.ext
  intro x
  have hd := Nat.dvd_gcd ((addOrderOf_map_dvd f x).trans (addOrderOf_dvd_natCard x))
    (addOrderOf_dvd_natCard (f x))
  rw [h.gcd_eq_one] at hd
  simpa only [one_nsmul] using addOrderOf_dvd_iff_nsmul_eq_zero.mp hd

/-- In either direction, any additive map on the two rational groups vanishes. -/
theorem cross_maps_zero (ha : Nat.card A = nR) (hb : Nat.card B = twistOrder) :
    (∀ f : A →+ B, f = 0) ∧ (∀ g : B →+ A, g = 0) := by
  have h : Nat.Coprime (Nat.card A) (Nat.card B) := by
    rw [ha, hb]
    exact orders_coprime
  exact ⟨hom_zero_of_coprime h, hom_zero_of_coprime h.symm⟩

/-- Every endomorphism of the product acts independently on the two factors. -/
theorem product_diagonal (ha : Nat.card A = nR) (hb : Nat.card B = twistOrder)
    (f : A × B →+ A × B) :
    ∃ g : A →+ A, ∃ k : B →+ B, f = g.prodMap k := by
  let l := f.comp (AddMonoidHom.inl A B)
  let r := f.comp (AddMonoidHom.inr A B)
  obtain ⟨hl, hr⟩ := cross_maps_zero ha hb
  refine ⟨(AddMonoidHom.fst A B).comp l, (AddMonoidHom.snd A B).comp r, ?_⟩
  apply AddMonoidHom.ext
  rintro ⟨x, y⟩
  have hx : (f (x, 0)).2 = 0 :=
    DFunLike.congr_fun (hl ((AddMonoidHom.snd A B).comp l)) x
  have hy : (f (0, y)).1 = 0 :=
    DFunLike.congr_fun (hr ((AddMonoidHom.fst A B).comp r)) y
  change f (x, y) = ((f (x, 0)).1, (f (0, y)).2)
  rw [show (x,y) = (x, (0 : B)) + (0, y) by simp, map_add]
  exact Prod.ext (by simp [hy]) (by simp [hx])

end CrossMaps

section Splitting

variable {A : Type*} [AddCommGroup A]

/-- An additive involution on an odd-order group gives unique plus and minus
components. The two signs can be extracted by taking half the sum and
half the difference with the image under the involution. -/
theorem odd_involution_split (ho : Odd (Nat.card A)) (σ : A →+ A)
    (hs : Function.Involutive σ) (x : A) :
    ∃! q : A × A, q.1 + q.2 = x ∧ σ q.1 = q.1 ∧ σ q.2 = -q.2 := by
  obtain ⟨k, hk⟩ := ho
  have half (y : A) : (k+1) • (y+y) = y := by
    rw [← two_nsmul, ← mul_smul, show (k+1)*2 = Nat.card A + 1 by omega,
      add_nsmul, card_nsmul_eq_zero', one_nsmul, zero_add]
  refine ⟨((k+1) • (x + σ x), (k+1) • (x - σ x)), ?_, ?_⟩
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [← nsmul_add, show (x + σ x) + (x - σ x) = x+x by abel, half]
    · rw [map_nsmul, map_add, hs x, add_comm (σ x)]
    · rw [map_nsmul, map_sub, hs x, ← neg_sub x (σ x), smul_neg]
  · rintro ⟨a,b⟩ ⟨hab,ha,hb⟩
    change a + b = x at hab
    change σ a = a at ha
    change σ b = -b at hb
    subst x
    rw [map_add, ha, hb, show a+b+(a + -b) = a+a by abel,
      show a+b-(a + -b) = b+b by abel, half, half]

end Splitting

end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.two_norms
#print axioms CompactDualSpectrum.GridComparison.P256.twist_minimum
#print axioms CompactDualSpectrum.GridComparison.P256.orders_coprime
#print axioms CompactDualSpectrum.GridComparison.P256.orders_odd
#print axioms CompactDualSpectrum.GridComparison.P256.cross_maps_zero
#print axioms CompactDualSpectrum.GridComparison.P256.product_diagonal
#print axioms CompactDualSpectrum.GridComparison.P256.odd_involution_split

import PrimeTowerFixed

/-!
# Two restrictions on transferring information from rational points

The first theorem requires no additive structure. In the marked orientation
of Tower.model, a map of Frobenius sets into a compatible sequence of
operators takes one value on the whole fixed locus. The second theorem
allows any additive map and any pointwise finite 3-power exponent.
Neither theorem concerns the running time of arbitrary algorithms.
-/

namespace CompactDualSpectrum.GridComparison.P256.Hesse.Tower

theorem fixed_locus_constant {X : Type*} (F : X → X)
    (π : ∀ r, Mat r) (a b : ∀ r, R r)
    (hπ : ∀ r, π r = a r • (1 : Mat r) + b r • model r)
    (hb : ∀ r, IsUnit (b r)) (f : X → ∀ r, Mat r)
    (horbit : ∀ x r, ∃ G : Mat r, (red r).mapMatrix G = 1 ∧
      G.det = 1 ∧ G * model r = f x r * G)
    (heq : ∀ x r, f (F x) r * π r = π r * f x r)
    (hcompat : ∀ x r, (prev r).mapMatrix (f x (r+1)) = f x r)
    (x : X) (hx : F x = x) : f x = model := by
  apply unique_branch (f x) _ (hcompat x)
  intro r
  apply (fixed_iff_orbit (f x r) (a r) (b r) (hb r)).mpr
  have he := heq x r
  rw [hx,hπ r] at he
  exact ⟨he, horbit x r⟩

theorem three_primary_image_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (x : A) (hx : nR • x = 0)
    (ht : ∃ k : ℕ, (3^k : ℕ) • f x = 0) : f x = 0 := by
  obtain ⟨k,hk⟩ := ht
  have hn : nR • f x = 0 := by rw [← map_nsmul, hx, map_zero]
  have hc : nR.Coprime (3^k) := Nat.Coprime.pow_right k (by decide +kernel)
  have he := congrArg (fun z : ℤ => z • f x) (Nat.gcd_eq_gcd_ab nR (3^k))
  dsimp only at he
  rw [hc.gcd_eq_one, Nat.cast_one, one_smul, add_smul,
    mul_comm (nR:ℤ), mul_smul, natCast_zsmul, hn, smul_zero,
    mul_comm (↑(3^k:ℕ):ℤ), mul_smul, natCast_zsmul, hk, smul_zero, add_zero] at he
  exact he

end CompactDualSpectrum.GridComparison.P256.Hesse.Tower

#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.fixed_locus_constant
#print axioms CompactDualSpectrum.GridComparison.P256.Hesse.Tower.three_primary_image_zero


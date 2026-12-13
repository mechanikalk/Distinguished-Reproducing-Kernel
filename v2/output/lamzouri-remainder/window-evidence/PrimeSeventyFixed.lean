import PrimeTightPeriod

/-!
# The identity line and the dimension forced by a prime period

If the projective return factor at x differs from the corresponding
power on the fixed line, the returning eigenspace excludes that line.
Otherwise a common scaling turns the return and the fixed line into
exact ones. The difference T x − x then belongs to the proper invariant
subspace range(T − 1). In characteristic zero that difference cannot
be fixed, since its q-fold sum along the orbit vanishes.
-/

namespace CompactDualSpectrum.Seventy

open CompactDualSpectrum.GridComparison
open CompactDualSpectrum.Transport (basePoint base_order scalar_return_iff finite_curve)

section Linear

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {q : ℕ}

/-- A nonconstant prime cycle with a nonzero fixed vector requires
the cyclotomic degree plus one. -/
theorem prime_fixed_linear (hq : Nat.Prime q)
    (hirr : Irreducible (Polynomial.cyclotomic q K))
    (T : Module.End K V) (x : V) (hret : (T^q) x = x) (hmove : T x ≠ x)
    (u : V) (hu : u ≠ 0) (hfix : T u = u) : q ≤ Module.finrank K V := by
  let W := LinearMap.range (T - 1)
  have hproper : W ≠ ⊤ := by
    intro ht
    have hinj : Function.Injective (T - 1 : Module.End K V) :=
      LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp ht)
    exact hu (hinj (by rw [map_zero, LinearMap.sub_apply, Module.End.one_apply, hfix, sub_self]))
  have stable : ∀ z ∈ W, T z ∈ W := by
    rintro z ⟨v, rfl⟩
    exact ⟨T v, by rw [LinearMap.sub_apply, LinearMap.sub_apply, Module.End.one_apply,
      Module.End.one_apply, map_sub]⟩
  let w := T x - x
  let y : W := ⟨w, ⟨x, rfl⟩⟩
  have hw : (T^q) w = w := by
    unfold w
    rw [map_sub, ← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hret]
  have hy : (T.restrict stable ^ q) y = y := by
    rw [Module.End.pow_restrict q stable]
    exact Subtype.ext hw
  by_contra! hd
  have hsmall : Module.finrank K W < q-1 :=
    by have hlt := Submodule.finrank_lt hproper; omega
  have hconst : T w = w := congrArg Subtype.val
    (Tight.prime_cycle_fixed hq hirr hsmall (T.restrict stable) y hy)
  have he (n : ℕ) : (T^n) x = x + (n:K) • w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_add, map_smul, hconst, Nat.cast_succ,
        add_smul, one_smul, add_comm _ w, ← add_assoc, show x + w = T x by
          unfold w; abel]
  have hz := he q
  rw [hret, eq_comm, add_eq_left] at hz
  exact (smul_ne_zero (Nat.cast_ne_zero.mpr hq.ne_zero) (sub_ne_zero.mpr hmove)) hz

/-- Passing from vectors to lines keeps this bound, even with different
return factors on the cycle and the fixed line. -/
theorem prime_fixed_projective (hq : Nat.Prime q)
    (hirr : Irreducible (Polynomial.cyclotomic q K))
    (A : Module.End K V) (x : V) (c : K) (hc : c ≠ 0)
    (hret : (A^q) x = c • x) (hmove : ∀ b : K, A x ≠ b • x)
    (u : V) (hu : u ≠ 0) (a : K) (ha : a ≠ 0) (hfix : A u = a • u) :
    q ≤ Module.finrank K V := by
  by_cases he : a^q = c
  · have ht : ((a⁻¹ • A)^q) x = x := by
      rw [smul_pow, LinearMap.smul_apply, inv_pow, he, hret, inv_smul_smul₀ hc]
    have hm : (a⁻¹ • A) x ≠ x := by
      rw [LinearMap.smul_apply, Ne, inv_smul_eq_iff₀ ha]
      exact hmove a
    exact prime_fixed_linear hq hirr _ x ht hm u hu
      (by rw [LinearMap.smul_apply, hfix, inv_smul_smul₀ ha])
  · let W := (A^q).eigenspace c
    have hproper : W ≠ ⊤ := by
      intro ht
      have humem : u ∈ W := ht.symm ▸ Submodule.mem_top
      have huA : A.HasEigenvector a u := Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr hfix, hu⟩
      exact he ((smul_left_inj hu).mp
        ((huA.pow_apply q).symm.trans (Module.End.mem_eigenspace_iff.mp humem)))
    let y : W := ⟨x, Module.End.mem_eigenspace_iff.mpr hret⟩
    have stable : ∀ z ∈ W, A z ∈ W := by
      intro z hz
      apply Module.End.mem_eigenspace_iff.mpr
      rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply,
        Module.End.mem_eigenspace_iff.mp hz, map_smul]
    have hy : (A.restrict stable ^ q) y = c • y := by
      rw [Module.End.pow_restrict q stable]
      exact Subtype.ext hret
    have hm (b : K) : A.restrict stable y ≠ b • y :=
      fun h => hmove b (congrArg Subtype.val h)
    have hmin := Tight.prime_projective_min hq hirr (A.restrict stable) y c hc hy hm
    have hlt := Submodule.finrank_lt hproper
    omega

end Linear

local instance : Fact pR.Prime := ⟨p256_field_prime⟩
local instance : Finite P256.E.Point := finite_curve

/-- The complex matrix may use entries outside the field of the representatives. -/
theorem fixed_period_bound {d q : ℕ} {K : Subfield ℂ} (hq : Nat.Prime q)
    (hd : q ∣ (nR - 1)/2) (hirr : Irreducible (Polynomial.cyclotomic q ↥K))
    (v : P256.E.Point → Fin d → ℂ) (hv : ∀ P j, v P j ∈ K)
    (hn : ∀ P, v P ≠ 0)
    (sep : ∀ P Q (a : ℂ), a ≠ 0 → v P = a • v Q → P = Q)
    (T : Module.End ℂ (Fin d → ℂ))
    (step : ∀ P, ∃ s : ℂ, s ≠ 0 ∧ T (v P) = s • v ((2:ℕ) • P)) :
    q ≤ d := by
  let f := fun P : P256.E.Point => (2:ℕ) • P
  have period (j : ℕ) : f^[j] basePoint = basePoint ↔ (nR - 1)/2 ∣ j := by
    unfold f
    rw [scalar_return_iff basePoint base_order, Nat.cast_ofNat,
      ← orderOf_dvd_iff_pow_eq_one, Plane.double_period]
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := Nat.pos_of_mul_pos_left (show 0 < q*k by rw [← hk]; decide)
  have hlt : k < (nR - 1)/2 := by
    rw [hk]
    exact lt_mul_of_one_lt_left hkpos hq.one_lt
  have hret := (period (k*q)).mpr (by rw [hk, Nat.mul_comm k q])
  have hmove : f^[k] basePoint ≠ basePoint :=
    fun h => hlt.not_ge (Nat.le_of_dvd hkpos ((period k).mp h))
  obtain ⟨B, y, c, hc, hr, hm, u, a, hu, ha, hfix⟩ :=
    Three.descended_cycle K v hv hn sep f 0 (nsmul_zero 2) basePoint (k*q) k hret hmove T step
  rw [pow_mul] at hr
  have he : B.HasEigenvector a u := Module.End.hasEigenvector_iff.mpr
    ⟨Module.End.mem_eigenspace_iff.mpr hfix, hu⟩
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    prime_fixed_projective hq hirr (B^k) y c hc hr hm u hu (a^k) (pow_ne_zero _ ha) (he.pow_apply k)

#print axioms prime_fixed_linear
#print axioms prime_fixed_projective
#print axioms fixed_period_bound

end CompactDualSpectrum.Seventy

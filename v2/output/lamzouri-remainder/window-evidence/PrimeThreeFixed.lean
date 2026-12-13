import PrimeThreeDimension

/-!
# A projective sixteen-cycle together with a fixed line

The fixed line supplies one additional dimension. If the two projective
return factors differ, the sixteenth-power eigenspace containing the
cycle omits the fixed line. Otherwise a common normalization fixes the
line pointwise, and the negative eigenspace of the eighth power carries
a genuine sixteen-cycle.
-/

namespace CompactDualSpectrum.Three

open CompactDualSpectrum.Direct (H)

variable {V : Type*} [AddCommGroup V] [Module H V] [FiniteDimensional H V]

omit [FiniteDimensional H V] in
private theorem stable_power (T : Module.End H V) (n : ℕ) (b : H) :
    ∀ z ∈ (T^n).eigenspace b, T z ∈ (T^n).eigenspace b := by
  intro z hz
  apply Module.End.mem_eigenspace_iff.mpr
  rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply,
    Module.End.mem_eigenspace_iff.mp hz, map_smul]

omit [FiniteDimensional H V] in
private theorem neg_distinct {w : V} (hw : w ≠ 0) : -w ≠ w := by
  intro he
  have h : (-1 : H) • w = (1 : H) • w := by rw [neg_one_smul, one_smul, he]
  have hbad := (smul_left_inj hw).mp h
  norm_num at hbad

/-- An exact sixteen-cycle and a nonzero fixed vector occupy at least five dimensions. -/
theorem sixteen_fixed_dimension (T : Module.End H V) (x : V) (h16 : (T^16) x = x)
    (h8 : (T^8) x ≠ x) (u : V) (hu : u ≠ 0) (hfix : T u = u) :
    5 ≤ Module.finrank H V := by
  let W := (T^8).eigenspace (-1)
  have stable : ∀ z ∈ W, T z ∈ W := stable_power T 8 (-1)
  have hproper : W ≠ ⊤ := by
    intro ht
    have humem : u ∈ W := ht.symm ▸ Submodule.mem_top
    have he : T.HasEigenvector 1 u :=
      Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr
        (by rw [one_smul, hfix]), hu⟩
    have h := Module.End.mem_eigenspace_iff.mp humem
    rw [he.pow_apply, one_pow, one_smul, neg_one_smul] at h
    exact neg_distinct hu h.symm
  let w := (T^8) x - x
  have hw : w ≠ 0 := sub_ne_zero.mpr h8
  have hw8 : (T^8) w = -w := by
    unfold w
    rw [map_sub, ← Module.End.mul_apply, ← pow_add, show 8+8 = (16 : ℕ) by decide,
      h16, neg_sub]
  have hw16 : (T^16) w = w := by
    rw [show 16 = 8+8 by decide, pow_add, Module.End.mul_apply, hw8, map_neg, hw8, neg_neg]
  let y : W := ⟨w, Module.End.mem_eigenspace_iff.mpr (by rw [neg_one_smul, hw8])⟩
  have hy16 : (T.restrict stable ^ 16) y = y := by
    rw [Module.End.pow_restrict 16 stable]
    exact Subtype.ext hw16
  have hy8 : (T.restrict stable ^ 8) y ≠ y := by
    rw [Module.End.pow_restrict 8 stable]
    intro h
    exact neg_distinct hw (hw8.symm.trans (congrArg Subtype.val h))
  exact lt_of_le_of_lt (sixteen_dimension _ y hy16 hy8) (Submodule.finrank_lt hproper)

/-- A fixed projective line raises the sixteen-cycle dimension bound from four to five. -/
theorem projective_fixed_dimension (A : Module.End H V) (x : V) (c : H) (hc : c ≠ 0)
    (h16 : (A^16) x = c • x) (h8 : ∀ a : H, (A^8) x ≠ a • x)
    (u : V) (hu : u ≠ 0) (a : H) (ha : a ≠ 0) (hfix : A u = a • u) :
    5 ≤ Module.finrank H V := by
  by_cases he : a^16 = c
  · let T := a⁻¹ • A
    have ht16 : (T^16) x = x := by
      unfold T
      rw [smul_pow, LinearMap.smul_apply, inv_pow, he, h16, inv_smul_smul₀ hc]
    have ht8 : (T^8) x ≠ x := by
      unfold T
      rw [smul_pow, LinearMap.smul_apply, inv_pow, Ne, inv_smul_eq_iff₀ (pow_ne_zero _ ha)]
      exact h8 _
    have ht : T u = u := by
      unfold T
      rw [LinearMap.smul_apply, hfix, inv_smul_smul₀ ha]
    exact sixteen_fixed_dimension T x ht16 ht8 u hu ht
  · let W := (A^16).eigenspace c
    have hproper : W ≠ ⊤ := by
      intro ht
      have humem : u ∈ W := ht.symm ▸ Submodule.mem_top
      have huA : A.HasEigenvector a u := Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr hfix, hu⟩
      exact he ((smul_left_inj hu).mp
        ((huA.pow_apply 16).symm.trans (Module.End.mem_eigenspace_iff.mp humem)))
    let y : W := ⟨x, Module.End.mem_eigenspace_iff.mpr h16⟩
    have stable : ∀ z ∈ W, A z ∈ W := stable_power A 16 c
    have hy16 : (A.restrict stable ^ 16) y = c • y := by
      rw [Module.End.pow_restrict 16 stable]
      exact Subtype.ext h16
    have hy8 (b : H) : (A.restrict stable ^ 8) y ≠ b • y := by
      rw [Module.End.pow_restrict 8 stable]
      exact fun h => h8 b (congrArg Subtype.val h)
    exact lt_of_le_of_lt (projective_dimension _ y c hc hy16 hy8) (Submodule.finrank_lt hproper)

#print axioms sixteen_fixed_dimension
#print axioms projective_fixed_dimension

end CompactDualSpectrum.Three

import PrimeJacobianScalars
import Mathlib.Data.Set.Card

/-!
# The two scalar actions give the same orbits

The integer representatives have the same type as the scalars obtained
by finite descent. The comparison uses only their residues modulo the
group order and applies to an arbitrary additive group of that order.
-/

namespace CompactDualSpectrum.GridComparison.P256

/-- The two distinct roots of the cyclotomic quadratic are mutual squares
and have product one. -/
theorem projection_scalar_roots (hn : nR.Prime) {a b : ZMod nR}
    (ha : a^2 + a + 1 = 0) (hb : b^2 + b + 1 = 0) (hab : a ≠ b) :
    a^2 = b ∧ b^2 = a ∧ a*b = 1 ∧ a ≠ 1 ∧ b ≠ 1 := by
  letI : Fact nR.Prime := ⟨hn⟩
  have hsum : a + b + 1 = 0 :=
    (mul_eq_zero.mp (show (a-b)*(a+b+1) = 0 by linear_combination ha - hb)).resolve_left
      (sub_ne_zero.mpr hab)
  have ha₂ : a^2 = b := by linear_combination ha - hsum
  have hb₂ : b^2 = a := by linear_combination hb - hsum
  refine ⟨ha₂, hb₂, ?_, ?_, ?_⟩
  · linear_combination a * hsum - ha
  · intro h
    exact hab (by rw [← ha₂, h, one_pow])
  · intro h
    exact hab (by rw [← hb₂, h, one_pow])

variable {A : Type*} [AddCommGroup A]

private theorem smul_eq_iff_residue (hn : nR.Prime) (hc : Nat.card A = nR)
    {x : A} (hx : x ≠ 0) (a b : ℤ) :
    a • x = b • x ↔ (a : ZMod nR) = (b : ZMod nR) := by
  have hd := addOrderOf_dvd_natCard x
  rw [hc] at hd
  have ho := (hn.eq_one_or_self_of_dvd _ hd).resolve_left (mt AddMonoid.addOrderOf_eq_one_iff.mp hx)
  rw [← sub_eq_zero, ← sub_smul, ← addOrderOf_dvd_iff_zsmul_eq_zero, ho,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]

/-- Both possible actions are mutual squares and mutual inverses. -/
theorem projection_actions (hn : nR.Prime) (hc : Nat.card A = nR) {r s : ℤ}
    (hr : (r : ZMod nR)^2 + r + 1 = 0) (hs : (s : ZMod nR)^2 + s + 1 = 0)
    (hrs : (r : ZMod nR) ≠ (s : ZMod nR)) (x : A) :
    r • (r • x) = s • x ∧ s • (s • x) = r • x ∧
    r • (s • x) = x ∧ s • (r • x) = x := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨hr₂, hs₂, hi, _, _⟩ := projection_scalar_roots hn hr hs hrs
  have he := smul_eq_iff_residue hn hc hx
  have hinv : (r*s) • x = (1 : ℤ) • x := (he _ _).mpr (by simpa using hi)
  rw [one_smul] at hinv
  simp only [← mul_smul]
  exact ⟨(he _ _).mpr (by rw [Int.cast_mul, ← sq, hr₂]),
    (he _ _).mpr (by rw [Int.cast_mul, ← sq, hs₂]), hinv, by rw [mul_comm, hinv]⟩

private theorem range_of_three_cycle {X : Type*} (f : X → X) (x : X)
    (h : f (f (f x)) = x) :
    (Set.range fun i : ℕ => f^[i] x) = {x, f x, f (f x)} := by
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    induction i with
    | zero => exact Or.inl rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with e | e | e
      · exact Or.inr (Or.inl (congrArg f e))
      · exact Or.inr (Or.inr (congrArg f e))
      · exact Or.inl ((congrArg f e).trans h)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- All nonnegative iterates, including the starting point. -/
def projectionOrbit (r : ℤ) (x : A) : Set A :=
  Set.range fun i : ℕ => (fun y : A => r • y)^[i] x

/-- The two choices traverse the same set in opposite directions. The
identity has a singleton orbit and all other orbits have size three. -/
theorem projection_orbits (hn : nR.Prime) (hc : Nat.card A = nR) {r s : ℤ}
    (hr : (r : ZMod nR)^2 + r + 1 = 0) (hs : (s : ZMod nR)^2 + s + 1 = 0)
    (hrs : (r : ZMod nR) ≠ (s : ZMod nR)) (x : A) :
    projectionOrbit r x = projectionOrbit s x ∧
    projectionOrbit r x = {x, r • x, s • x} ∧
    (x = 0 → (projectionOrbit r x).ncard = 1) ∧
    (x ≠ 0 → (projectionOrbit r x).ncard = 3) := by
  obtain ⟨hr₂, hs₂, hrs₁, hsr₁⟩ := projection_actions hn hc hr hs hrs x
  have er : projectionOrbit r x = {x, r • x, s • x} := by
    unfold projectionOrbit
    rw [range_of_three_cycle _ _ (by rw [hr₂, hrs₁]), hr₂]
  have es : projectionOrbit s x = {x, s • x, r • x} := by
    unfold projectionOrbit
    rw [range_of_three_cycle _ _ (by rw [hs₂, hsr₁]), hs₂]
  refine ⟨?_, er, ?_, ?_⟩
  · rw [er, es]
    ext y
    simp [or_comm]
  · intro hx
    rw [er, hx]
    simp
  · intro hx
    obtain ⟨_, _, _, hr₁, hs₁⟩ := projection_scalar_roots hn hr hs hrs
    have he := smul_eq_iff_residue hn hc hx
    have hxr : x ≠ r • x := by simpa using mt (he 1 r).mp (by simpa using hr₁.symm)
    have hxs : x ≠ s • x := by simpa using mt (he 1 s).mp (by simpa using hs₁.symm)
    have hne : r • x ≠ s • x := mt (he r s).mp hrs
    have hmem : x ∉ ({r • x, s • x} : Set A) := by simp [hxr, hxs]
    rw [er, Set.ncard_insert_of_notMem hmem, Set.ncard_pair hne]

end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.projection_scalar_roots
#print axioms CompactDualSpectrum.GridComparison.P256.projection_actions
#print axioms CompactDualSpectrum.GridComparison.P256.projection_orbits

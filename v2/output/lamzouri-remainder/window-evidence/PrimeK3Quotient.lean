import PrimeOrientedTriple

/-!
# The order-three quotient and maps back to an elliptic group

The geometric rotation on pairs is `chordCycle`. The trace computed here
uses all three translates, including repetitions at fixed points. The
intermediate space need only identify each pair with its rotation.

In the geometric application one first pulls a rational map back to the
product. Its extension as an additive map plus a constant, and invariance
of the extension, are geometric inputs. The argument below also applies
directly on a finite group of the published order.
-/

namespace CompactDualSpectrum.GridComparison.P256

variable {A B X : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Fixed points are the diagonal copy of the 3-torsion. -/
theorem k3_fixed_iff (x y : A) :
    chordCycle (x,y) = (x,y) ↔ y = x ∧ (3 : ℕ) • x = 0 := by
  change (y, -x-y) = (x,y) ↔ _
  rw [Prod.mk.injEq]
  apply and_congr_right
  intro hy
  subst y
  rw [← sub_eq_zero, show -x-x-x = -((3 : ℕ) • x) by abel, neg_eq_zero]

/-- Summing any additive map over the three oriented pairs gives zero. -/
theorem k3_trace (f : A × A →+ B) (z : A × A) :
    f z + f (chordCycle z) + f (chordCycle (chordCycle z)) = 0 := by
  rw [← map_add, ← map_add, chordCycle_sum, map_zero]

theorem k3_invariant_torsion (f : A × A →+ B)
    (hf : ∀ z, f (chordCycle z) = f z) (z : A × A) : (3 : ℕ) • f z = 0 := by
  have h := k3_trace f z
  rw [hf (chordCycle z), hf z] at h
  exact (show (3 : ℕ) • f z = f z + f z + f z by abel).trans h

/-- This description still holds when the source is not 3-divisible. -/
theorem k3_invariant_iff (f : A × A →+ B) :
    (∀ z, f (chordCycle z) = f z) ↔
    ∃ ℓ : A →+ B, (∀ t, (3 : ℕ) • ℓ t = 0) ∧ ∀ x y, f (x,y) = ℓ (x-y) := by
  constructor
  · intro hf
    let ℓ : A →+ B := f.comp (AddMonoidHom.inl A A)
    refine ⟨ℓ, fun t => k3_invariant_torsion f hf (t,0), ?_⟩
    intro x y
    have he : f (0,y) = f (-y,0) := by
      have h := hf (-y,0)
      change f (0,-(-y)-0) = _ at h
      rwa [neg_neg, sub_zero] at h
    change f (x,y) = f (x-y,0)
    rw [show (x,y) = (x,0) + (0,y) by simp, map_add, he, ← map_add]
    simp [sub_eq_add_neg]
  · rintro ⟨ℓ,hℓ,he⟩ ⟨x,y⟩
    change f (y,-x-y) = f (x,y)
    rw [he,he,show y-(-x-y) = (x-y) + (3 : ℕ) • y by abel,
      map_add, map_nsmul, hℓ, add_zero]

/-- A rotation-invariant additive map vanishes on any 3-divisible source. -/
theorem k3_invariant_zero (h3 : Function.Surjective (fun x : A => (3 : ℕ) • x))
    (f : A × A →+ B) (hf : ∀ z, f (chordCycle z) = f z) : f = 0 := by
  obtain ⟨ℓ,hℓ,he⟩ := (k3_invariant_iff f).mp hf
  apply AddMonoidHom.ext
  rintro ⟨x,y⟩
  obtain ⟨a,ha⟩ := h3 (x-y)
  change f (x,y) = 0
  rw [he, ← ha, map_nsmul, hℓ]

/-- If a translated additive map factors through any invariant observation,
its constant term is the only part visible on the quotient image. -/
theorem k3_factor_constant (h3 : Function.Surjective (fun x : A => (3 : ℕ) • x))
    (q : A × A → X) (hq : ∀ z, q (chordCycle z) = q z)
    (F : X → B) (f : A × A →+ B) (c : B) (h : ∀ z, F (q z) = f z + c) :
    f = 0 ∧ ∀ z, F (q z) = c := by
  have hf : ∀ z, f (chordCycle z) = f z := by
    intro z
    apply add_right_cancel (b := c)
    rw [← h, ← h, hq]
  have hz := k3_invariant_zero h3 f hf
  exact ⟨hz, fun z => by rw [h, hz, AddMonoidHom.zero_apply, zero_add]⟩

/-- Multiplication by three has a two-sided inverse on the rational group.
Only the published order is needed here, independently of its primality. -/
theorem k3_three_bijective (hc : Nat.card A = nR) :
    Function.Bijective (fun x : A => (3 : ℕ) • x) := by
  let k := (2*nR+1)/3
  have hk : 3*k = 2*nR+1 := by unfold k; decide +kernel
  have h (x : A) : (3*k) • x = x := by
    rw [hk, add_smul, mul_smul, ← hc, card_nsmul_eq_zero', smul_zero, zero_add, one_smul]
  have hl : Function.LeftInverse (fun x : A => k • x) (fun x => (3 : ℕ) • x) := by
    intro x
    simpa only [← mul_smul, mul_comm k] using h x
  have hr : Function.RightInverse (fun x : A => k • x) (fun x => (3 : ℕ) • x) := by
    intro x
    exact (mul_smul 3 k x).symm.trans (h x)
  exact ⟨hl.injective, hr.surjective⟩

theorem k3_rational_fixed_iff (hc : Nat.card A = nR) (z : A × A) :
    chordCycle z = z ↔ z = 0 := by
  obtain ⟨x,y⟩ := z
  constructor
  · intro hz
    obtain ⟨hy,hx⟩ := (k3_fixed_iff x y).mp hz
    have h : x = 0 := (k3_three_bijective hc).injective (by simpa using hx)
    rw [hy,h]
    rfl
  · rintro hz
    rw [hz, map_zero]

theorem k3_rational_factor_constant (hc : Nat.card A = nR)
    (q : A × A → X) (hq : ∀ z, q (chordCycle z) = q z)
    (F : X → B) (f : A × A →+ B) (c : B) (h : ∀ z, F (q z) = f z + c) :
    f = 0 ∧ ∀ z, F (q z) = c :=
  k3_factor_constant (k3_three_bijective hc).surjective q hq F f c h

end CompactDualSpectrum.GridComparison.P256

#print axioms CompactDualSpectrum.GridComparison.P256.k3_fixed_iff
#print axioms CompactDualSpectrum.GridComparison.P256.k3_trace
#print axioms CompactDualSpectrum.GridComparison.P256.k3_invariant_torsion
#print axioms CompactDualSpectrum.GridComparison.P256.k3_invariant_iff
#print axioms CompactDualSpectrum.GridComparison.P256.k3_invariant_zero
#print axioms CompactDualSpectrum.GridComparison.P256.k3_factor_constant
#print axioms CompactDualSpectrum.GridComparison.P256.k3_three_bijective
#print axioms CompactDualSpectrum.GridComparison.P256.k3_rational_fixed_iff
#print axioms CompactDualSpectrum.GridComparison.P256.k3_rational_factor_constant

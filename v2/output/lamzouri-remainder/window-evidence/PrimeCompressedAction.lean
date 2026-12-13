import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.Abel

/-!
# Scalar action on compressed states

The first obstruction works with arbitrary labels of finite-exponent
modules. The second uses only deterministic advancement of a prime
cycle and the number of children per label. No additivity of a label
map, nor a group structure on the labels, is assumed.
-/

namespace CompactDualSpectrum.PrimeDistance

section Tripling
variable {A V S : Type*} [AddCommGroup A] [AddCommGroup V]

/-- A quotient of a nilpotent tripling action cannot be a nonconstant
factor of a group on which tripling is surjective. Only representatives
of states in the image need to exist. -/
theorem tripling_collapse (r : ℕ) (hkill : ∀ v : V, (3^r:ℕ) • v = 0)
    (hsur : Function.Surjective (fun x : A => (3^r:ℕ) • x))
    (q : V → S) (f : A → S) (hlift : ∀ x, ∃ v, f x = q v)
    (hstep : ∀ x v, f x = q v → f ((3:ℕ) • x) = q ((3:ℕ) • v)) (x : A) :
    f x = q 0 := by
  have hit (k : ℕ) (y : A) (v : V) (h : f y = q v) :
      f ((3^k:ℕ) • y) = q ((3^k:ℕ) • v) := by
    induction k with
    | zero => simpa
    | succ k ih => rw [pow_succ',mul_smul,mul_smul]; exact hstep _ _ ih
  obtain ⟨y,hy⟩ := hsur x
  obtain ⟨v,hv⟩ := hlift y
  exact hy ▸ ((hit r y v hv).trans (congrArg q (hkill v)))

theorem surjective_three_pow {n : ℕ} (hn : n.Coprime 3) (hA : ∀ x : A, n • x = 0)
    (r : ℕ) : Function.Surjective (fun x : A => (3^r:ℕ) • x) := by
  intro y
  refine ⟨Nat.gcdB n (3^r) • y, ?_⟩
  have h := congrArg (fun k : ℤ => k • y) (Nat.gcd_eq_gcd_ab n (3^r))
  dsimp only at h
  rw [(hn.pow_right r).gcd_eq_one, Nat.cast_one, one_smul, add_smul,
    mul_comm (n:ℤ), mul_smul, natCast_zsmul,hA,smul_zero,zero_add,
    mul_smul,natCast_zsmul] at h
  exact h.symm

abbrev Plane (r : ℕ) := ZMod (3^r) × ZMod (3^r)

/-- In the chart for torsion 3^(r+1), the coordinate precision is 3^r.
The quotient q may be an orbit label or any further compression. -/
theorem chart_tripling {n : ℕ} (hn : n.Coprime 3) (hA : ∀ x : A, n • x = 0)
    (r : ℕ) (q : Plane r → S) (f : A → S) (hlift : ∀ x, ∃ v, f x = q v)
    (hstep : ∀ x v, f x = q v → f ((3:ℕ) • x) = q ((3:ℕ) • v)) :
    ∀ x, f x = q 0 := by
  apply tripling_collapse r _ (surjective_three_pow hn hA r) q f hlift hstep
  intro v
  have aux (w : ZMod (3^r)) : (3^r:ℕ) • w = 0 := by
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  exact Prod.ext (aux v.1) (aux v.2)

end Tripling

section Tower
variable {A B : Type*} [AddCommGroup A] {g : A}

/-- A nonzero step generates every translation of a group of prime size. -/
theorem step_generates (hp : (Nat.card A).Prime) (hg : g ≠ 0) (x : A) :
    ∃ k : ℕ, k • g = x := by
  letI : Fact (Nat.card A).Prime := ⟨hp⟩
  letI : Finite A := Nat.finite_of_card_ne_zero hp.ne_zero
  have ht := zmultiples_eq_top_of_prime_card (p := Nat.card A) rfl hg
  have hx : x ∈ (AddSubmonoid.multiples g : Set A) := by
    rw [multiples_eq_zmultiples,ht]
    exact AddSubgroup.mem_top _
  exact hx

/-- A label whose next value is determined by its present value on a
prime cycle must be constant or injective. -/
theorem step_rigidity (hp : (Nat.card A).Prime) (hg : g ≠ 0) (f : A → B)
    (hstep : ∀ x y, f x = f y → f (x+g) = f (y+g)) :
    (∀ x, f x = f 0) ∨ Function.Injective f := by
  have ht (x y z : A) (h : f x = f y) : f (x+z) = f (y+z) := by
    obtain ⟨k,rfl⟩ := step_generates hp hg z
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [succ_nsmul,← add_assoc,← add_assoc]
      exact hstep _ _ ih
  by_cases hi : Function.Injective f
  · exact Or.inr hi
  left
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨a,b,hab,hne⟩ := hi
  have he (z : A) : f (z+(a-b)) = f z := by
    have h := ht a b (z-b) hab
    rwa [show a + (z-b) = z+(a-b) by abel, show b+(z-b)=z by abel] at h
  intro x
  obtain ⟨k,rfl⟩ := step_generates hp (sub_ne_zero.mpr hne) x
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul,he,ih]

/-- Even an arbitrary deterministic update, separately chosen at each
level, cannot implement the prime cycle on a compatible bounded-branch
tower. There is no restriction on the computation used by the update. -/
theorem bounded_tower_constant (hp : (Nat.card A).Prime) (hg : g ≠ 0)
    {S : ℕ → Type*} [∀ r, Finite (S r)]
    (drop : ∀ r, S (r+1) → S r)
    (small : Nat.card (S 0) < Nat.card A)
    (branches : ∀ r (y : S r), Nat.card {z : S (r+1) // drop r z = y} < Nat.card A)
    (f : ∀ r, A → S r)
    (consistent : ∀ r x, drop r (f (r+1) x) = f r x)
    (advance : ∀ r x y, f r x = f r y → f r (x+g) = f r (y+g)) :
    ∀ r x, f r x = f r 0 := by
  intro r
  induction r with
  | zero =>
    exact (step_rigidity hp hg _ (advance 0)).resolve_right fun h =>
      small.not_ge (Nat.card_le_card_of_injective _ h)
  | succ r ih =>
    refine (step_rigidity hp hg _ (advance (r+1))).resolve_right ?_
    intro inj
    let i : A → {z : S (r+1) // drop r z = f r 0} :=
      fun x => ⟨f (r+1) x, (consistent r x).trans (ih x)⟩
    have hi : Function.Injective i := fun _ _ h => inj (congrArg Subtype.val h)
    exact (branches r _).not_ge (Nat.card_le_card_of_injective i hi)

end Tower

end CompactDualSpectrum.PrimeDistance

#print axioms CompactDualSpectrum.PrimeDistance.tripling_collapse
#print axioms CompactDualSpectrum.PrimeDistance.surjective_three_pow
#print axioms CompactDualSpectrum.PrimeDistance.chart_tripling
#print axioms CompactDualSpectrum.PrimeDistance.step_generates
#print axioms CompactDualSpectrum.PrimeDistance.step_rigidity
#print axioms CompactDualSpectrum.PrimeDistance.bounded_tower_constant


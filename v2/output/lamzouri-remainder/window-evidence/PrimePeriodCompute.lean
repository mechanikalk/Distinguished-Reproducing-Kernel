import PrimeCyclicCharacters

/-!
# Folded reciprocal Gaussian periods

For r = 2d+1 a symmetric cyclic vector has one coefficient at zero
and d pairs indexed by i and -i. The multiplication below computes
only the d+1 independent outputs, pairing j and -j before multiplying.
Each convolution uses (d+1)² coefficient products. Evaluating at an r-th root z sends
the shifted input to z + z⁻¹ + a. In particular, when r is an odd prime
the nontrivial evaluations use the Gaussian period for the subgroup {±1}.
-/

namespace CompactDualSpectrum

open AddMonoidAlgebra

namespace PeriodCompute

variable {n d : ℕ}

private abbrev Index (d : ℕ) := ZMod (2 * d + 1)

private abbrev Algebra (n d : ℕ) := AddMonoidAlgebra (ZMod n) (Index d)

private abbrev Coeffs (n d : ℕ) := Vector (ZMod n) (d+1)

private def foldIndex (i : Index d) : Fin (d + 1) :=
  if hi : i.val ≤ d then ⟨i.val, by omega⟩ else ⟨2 * d + 1 - i.val, by omega⟩

private theorem foldIndex_spec (i : Index d) :
    ((foldIndex i).val : Index d) = i ∨ ((foldIndex i).val : Index d) = -i := by
  unfold foldIndex
  split
  · exact Or.inl (ZMod.natCast_zmod_val i)
  · right
    dsimp only
    rw [Nat.cast_sub (ZMod.val_lt i).le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]

private def tabulate (f : Index d → ZMod n) : Coeffs n d :=
  Vector.ofFn fun i ↦ f i.val

private def coeff (x : Coeffs n d) (i : Index d) : ZMod n := x[(foldIndex i).val]'(foldIndex i).isLt

private theorem coeff_tabulate (f : Index d → ZMod n) (hs : ∀ i, f (-i) = f i) (i : Index d) :
    coeff (tabulate f) i = f i := by
  simp [coeff, tabulate]
  rcases foldIndex_spec i with h | h
  · rw [h]
  · rw [h, hs i]

private def Represents (x : Coeffs n d) (f : Algebra n d) : Prop :=
  (∀ i, coeff x i = f i) ∧ (∀ i, f (-i) = f i)

private theorem pair_sum (f : Index d → ZMod n) :
    (∑ j, f j) = f 0 + ∑ k ∈ Finset.range d,
      (f ((k+1 : ℕ) : Index d) + f (-((k+1 : ℕ) : Index d))) := by
  have he : (∑ j, f j) = ∑ k ∈ Finset.range (2*d+1), f k := by
    refine Finset.sum_bij (fun i _ ↦ i.val)
      (fun i _ ↦ Finset.mem_range.mpr (ZMod.val_lt i))
      (fun _ _ _ _ hi ↦ ZMod.val_injective _ hi) ?_ ?_
    · intro k hk
      exact ⟨k, Finset.mem_univ _, (ZMod.val_natCast _ _).trans
        (Nat.mod_eq_of_lt (Finset.mem_range.mp hk))⟩
    · intro j _
      rw [ZMod.natCast_zmod_val]
  rw [he, Finset.sum_range_succ', Nat.cast_zero, add_comm,
    show Finset.range (2*d) = Finset.range (d+d) by rw [two_mul],
    Finset.sum_range_add, Finset.sum_add_distrib]
  congr 2
  rw [← Finset.sum_range_reflect (fun k ↦ f ((d+k+1 : ℕ) : Index d)) d]
  refine Finset.sum_congr rfl (fun k hk ↦ ?_)
  have hk' := Finset.mem_range.mp hk
  rw [show d + (d - 1 - k) + 1 = 2 * d + 1 - (k+1) by omega,
    Nat.cast_sub (by omega : k + 1 ≤ 2 * d + 1), ZMod.natCast_self, zero_sub]

/-- Pair j and -j before multiplying. A coefficient uses d+1 products. -/
private def productCoeff (x y : Coeffs n d) (i : Index d) : ZMod n :=
  coeff x 0 * coeff y i + ∑ k ∈ Finset.range d,
    let j := ((k+1 : ℕ) : Index d)
    coeff x j * (coeff y (-j + i) + coeff y (j + i))

private def convolution (x y : Coeffs n d) : Coeffs n d :=
  tabulate (productCoeff x y)

private theorem convolution_spec {x y : Coeffs n d} {f g : Algebra n d}
    (hx : Represents x f) (hy : Represents y g) : Represents (convolution x y) (f * g) := by
  let h : Index d → ZMod n := fun i ↦ ∑ j : Index d, coeff x j * coeff y (-j + i)
  have hpair : productCoeff x y = h := by
    funext i
    unfold h productCoeff
    rw [pair_sum, neg_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    dsimp only
    rw [mul_add, neg_neg, hx.1, hx.1, hx.2]
  have he (i : Index d) : h i = (f * g) i := by
    rw [AddMonoidAlgebra.mul_apply_left, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
    exact Finset.sum_congr rfl (fun j _ ↦ congrArg₂ (· * ·) (hx.1 j) (hy.1 (-j + i)))
  have hs (i : Index d) : h (-i) = h i := by
    unfold h
    refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun j ↦ ?_)
    rw [Equiv.neg_apply, hx.1, hx.1, hy.1, hy.1, hx.2,
      show -j + -i = -(- -j + i) by abel, hy.2]
  rw [convolution, hpair]
  exact ⟨fun i ↦ (coeff_tabulate h hs i).trans (he i), fun i ↦ by rw [← he, ← he, hs]⟩

private def step (x : Coeffs n d × ℕ) (y : Coeffs n d) : Coeffs n d × ℕ :=
  (convolution x.1 y, x.2 + 1)

private def power (x : Coeffs n d) (e : ℕ) : Coeffs n d × ℕ :=
  if e = 0 then (tabulate (fun i ↦ if 0 = i then 1 else 0), 0)
  else if e = 1 then (x, 0)
  else
    let half := power x (e / 2)
    let square := step half half.1
    if e % 2 = 0 then square else step square x
termination_by e
decreasing_by omega

private theorem power_spec {x : Coeffs n d} {f : Algebra n d}
    (hx : Represents x f) (e : ℕ) : Represents (power x e).1 (f ^ e) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [power]
    split
    · subst e
      have hs (i : Index d) :
          (if 0 = -i then (1 : ZMod n) else 0) = (if 0 = i then 1 else 0) := by
        simp [eq_comm]
      rw [pow_zero]
      constructor
      · intro i
        dsimp only
        rw [coeff_tabulate _ hs, AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_apply]
      · intro i
        rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_apply,
          AddMonoidAlgebra.single_apply, hs]
    split
    · subst e
      rwa [pow_one]
    have hh := ih (e / 2) (by omega)
    have hs := convolution_spec hh hh
    dsimp only
    split
    · rw [← pow_add, show e / 2 + e / 2 = e by omega] at hs
      exact hs
    · have hm := convolution_spec hs hx
      rw [← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega] at hm
      exact hm

private def linear (j : Index d) (a : ZMod n) (i : Index d) : ZMod n :=
  (if j = i then 1 else 0) + (if -j = i then 1 else 0) + (if 0 = i then a else 0)

private theorem linear_symm (j : Index d) (a : ZMod n) (i : Index d) :
    linear j a (-i) = linear j a i := by
  unfold linear
  simp only [neg_inj, show j = -i ↔ -j = i by rw [neg_eq_iff_eq_neg],
    show 0 = -i ↔ 0 = i by simp [eq_comm]]
  rw [add_comm (if -j = i then (1 : ZMod n) else 0)]

private theorem linear_spec (j : Index d) (a : ℕ) (i : Index d) :
    linear j (a : ZMod n) i =
      (single j (1 : ZMod n) + single (-j) 1 + (a : Algebra n d) : Algebra n d) i := by
  simp only [linear, AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.coe_add, Pi.add_apply,
    AddMonoidAlgebra.single_apply]

end PeriodCompute

open PeriodCompute

/-- Return the result and the number of folded multiplications. -/
def periodRun (n d a : ℕ) : Bool × ℕ :=
  let lhs := power (tabulate (linear (1 : ZMod (2*d+1)) (a : ZMod n))) n
  (decide (∀ i : ZMod (2*d+1), coeff lhs.1 i = linear (n : ZMod (2*d+1)) (a : ZMod n) i), lhs.2)

def periodTest (n d a : ℕ) : Bool := (periodRun n d a).1

/-- Number of folded convolutions used by binary powering. -/
def periodConvolutions (n d a : ℕ) : ℕ := (periodRun n d a).2

theorem periodConvolutions_le_log2 (n d a : ℕ) :
    periodConvolutions n d a ≤ 2 * n.log2 := by
  have aux (x : Coeffs n d) (e : ℕ) : (power x e).2 ≤ 2 * e.log2 := by
    induction e using Nat.strong_induction_on with
    | h e ih =>
      rw [power]
      split
      · exact Nat.zero_le _
      split
      · exact Nat.zero_le _
      have hh := ih (e / 2) (by omega)
      rw [Nat.log2_def e, if_pos (by omega : 2 ≤ e)]
      dsimp only
      split <;> dsimp only [step] <;> omega
  exact aux (tabulate (linear (1 : Index d) (a : ZMod n))) n

theorem periodConvolutions_pos {n : ℕ} (hn : 1 < n) (d a : ℕ) :
    0 < periodConvolutions n d a := by
  unfold periodConvolutions periodRun
  dsimp only
  rw [power, if_neg (by omega : n ≠ 0), if_neg hn.ne']
  dsimp only
  split <;> exact Nat.succ_pos _

theorem periodConvolutions_eq (n d a b : ℕ) :
    periodConvolutions n d a = periodConvolutions n d b := by
  have aux (x y : Coeffs n d) (e : ℕ) : (power x e).2 = (power y e).2 := by
    induction e using Nat.strong_induction_on with
    | h e ih =>
      conv_lhs => rw [power]
      conv_rhs => rw [power]
      split
      · rfl
      split
      · rfl
      have hh := ih (e / 2) (by omega)
      dsimp only
      split <;> dsimp only [step] <;> rw [hh]
  exact aux (tabulate (linear (1 : Index d) (a : ZMod n)))
    (tabulate (linear (1 : Index d) (b : ZMod n))) n

/-- Exact semantics of the computed coefficient test. -/
theorem periodTest_iff (n d a : ℕ) :
    periodTest n d a = true ↔
      (single (1 : ZMod (2*d+1)) (1 : ZMod n) + single (-1) 1 +
        (a : AddMonoidAlgebra (ZMod n) (ZMod (2*d+1)))) ^ n =
      (single (1 : ZMod (2*d+1)) (1 : ZMod n)) ^ n + (single (-1) 1) ^ n +
        (a : AddMonoidAlgebra (ZMod n) (ZMod (2*d+1))) := by
  have hlin : Represents (tabulate (linear (1 : Index d) (a : ZMod n)))
      (single (1 : Index d) (1 : ZMod n) + single (-1) 1 + (a : Algebra n d)) := by
    constructor
    · intro i
      rw [coeff_tabulate _ (linear_symm _ _), linear_spec]
    · intro i
      rw [← linear_spec, ← linear_spec, linear_symm]
  have hp := (power_spec hlin n).1
  unfold periodTest periodRun
  dsimp only
  rw [decide_eq_true_eq, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow, one_pow,
    nsmul_eq_mul, mul_one, nsmul_eq_mul, mul_neg, mul_one]
  simp only [hp, linear_spec]
  exact ⟨fun h ↦ AddMonoidAlgebra.ext h, fun h i ↦ by rw [h]⟩

/-- Every prime passes every shifted Gaussian-period identity. -/
theorem periodTest_prime {n : ℕ} (hp : n.Prime) (d a : ℕ) : periodTest n d a = true := by
  haveI : Fact n.Prime := ⟨hp⟩
  haveI : CharP (AddMonoidAlgebra (ZMod n) (ZMod (2*d+1))) n := by
    constructor
    intro k
    rw [AddMonoidAlgebra.natCast_def, single_eq_zero, ZMod.natCast_eq_zero_iff]
  have ha : (a : AddMonoidAlgebra (ZMod n) (ZMod (2*d+1))) ^ n = a :=
    map_natCast (frobenius _ n) a
  rw [periodTest_iff, add_pow_char, add_pow_char, ha]

/-- A passing test gives the shift identity at all reciprocal pairs in
every residue characteristic dividing n. -/
theorem periodTest_eval {n d a p : ℕ} (_hp : p.Prime) (hd : p ∣ n)
    (ht : periodTest n d a = true) {K : Type*} [Field K] [CharP K p]
    {z : K} (hz : z ^ (2*d+1) = 1) :
    (z + z⁻¹ + (a : K)) ^ n = z ^ n + (z ^ n)⁻¹ + (a : K) := by
  let ev := AddMonoidAlgebra.liftNCRingHom (ZMod.castHom hd K) (modeCharacter z hz)
    (fun _ _ ↦ Commute.all _ _)
  have hev : ev (single (1 : ZMod (2*d+1)) (1 : ZMod n)) = z := by
    rw [show ev = _ from rfl, liftNCRingHom_single, map_one, one_mul]
    change z ^ (1 : ZMod (2*d+1)).val = z
    rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hz, pow_one]
  have hevi : ev (single (-1 : ZMod (2*d+1)) (1 : ZMod n)) = z⁻¹ := by
    apply Eq.symm
    apply inv_eq_of_mul_eq_one_right
    rw [← hev, ← map_mul, single_mul_single, add_neg_cancel, one_mul,
      ← AddMonoidAlgebra.one_def, map_one]
  simpa only [map_pow, map_add, map_natCast, hev, hevi, inv_pow]
    using congrArg ev ((periodTest_iff n d a).mp ht)

end CompactDualSpectrum

#print axioms CompactDualSpectrum.periodConvolutions_le_log2
#print axioms CompactDualSpectrum.periodConvolutions_pos
#print axioms CompactDualSpectrum.periodConvolutions_eq
#print axioms CompactDualSpectrum.periodTest_iff
#print axioms CompactDualSpectrum.periodTest_prime
#print axioms CompactDualSpectrum.periodTest_eval

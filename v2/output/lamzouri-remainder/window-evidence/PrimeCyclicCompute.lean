import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.ZMod.Basic

/-!
# Executable cyclic polynomial congruences

The vector entries are indexed by exponents modulo r, with coefficients
modulo n. Binary powering stores each convolution in a new vector and
increments a counter at each multiplication. The correctness proof compares
these vectors with the cyclic group algebra.
-/

namespace CompactDualSpectrum

namespace CyclicCompute

variable {n r : ℕ} [NeZero r]

private def tabulate (f : ZMod r → ZMod n) : Vector (ZMod n) r :=
  Vector.ofFn fun i ↦ f i.val

private def coeff (x : Vector (ZMod n) r) (i : ZMod r) : ZMod n :=
  x[i.val]'i.val_lt

private theorem coeff_tabulate (f : ZMod r → ZMod n) (i : ZMod r) :
    coeff (tabulate f) i = f i := by
  simp [coeff, tabulate]

private def convolution (x y : Vector (ZMod n) r) : Vector (ZMod n) r :=
  tabulate fun i ↦ ∑ j : ZMod r, coeff x j * coeff y (-j + i)

private def Represents (x : Vector (ZMod n) r) (f : AddMonoidAlgebra (ZMod n) (ZMod r)) : Prop :=
  ∀ i, coeff x i = f i

private theorem convolution_spec {x y : Vector (ZMod n) r}
    {f g : AddMonoidAlgebra (ZMod n) (ZMod r)} (hx : Represents x f) (hy : Represents y g) :
    Represents (convolution x y) (f * g) := by
  intro i
  rw [convolution, coeff_tabulate, AddMonoidAlgebra.mul_apply_left,
    Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  exact Finset.sum_congr rfl (fun j _ ↦ congrArg₂ (· * ·) (hx j) (hy (-j + i)))

private def step (x : Vector (ZMod n) r × ℕ) (y : Vector (ZMod n) r) :
    Vector (ZMod n) r × ℕ :=
  (convolution x.1 y, x.2 + 1)

private def power (x : Vector (ZMod n) r) (e : ℕ) : Vector (ZMod n) r × ℕ :=
  if e = 0 then (tabulate (fun i ↦ if 0 = i then 1 else 0), 0)
  else if e = 1 then (x, 0)
  else
    let half := power x (e / 2)
    let square := step half half.1
    if e % 2 = 0 then square else step square x
termination_by e
decreasing_by omega

private theorem power_spec {x : Vector (ZMod n) r} {f : AddMonoidAlgebra (ZMod n) (ZMod r)}
    (hx : Represents x f) (e : ℕ) : Represents (power x e).1 (f ^ e) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [power]
    split
    · subst e
      intro i
      dsimp only
      rw [coeff_tabulate, pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_apply]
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

private theorem power_count (x : Vector (ZMod n) r) (e : ℕ) :
    (power x e).2 ≤ 2 * e.log2 := by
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

private def linear (j : ZMod r) (a : ZMod n) (i : ZMod r) : ZMod n :=
  (if j = i then 1 else 0) + (if 0 = i then a else 0)

omit [NeZero r] in
private theorem linear_spec (j : ZMod r) (a : ℕ) (i : ZMod r) :
    linear j (a : ZMod n) i =
      (AddMonoidAlgebra.single j (1 : ZMod n) + (a : AddMonoidAlgebra (ZMod n) (ZMod r))) i := by
  rw [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.coe_add, Pi.add_apply,
    AddMonoidAlgebra.single_apply, AddMonoidAlgebra.single_apply]
  rfl

end CyclicCompute

open CyclicCompute

/-- Return the decision and the number of cyclic convolutions from the same run. -/
def aksCyclicRun (n r a : ℕ) [NeZero r] : Bool × ℕ :=
  let lhs := power (tabulate (linear (1 : ZMod r) (a : ZMod n))) n
  (decide (∀ i : ZMod r, coeff lhs.1 i = linear (n : ZMod r) (a : ZMod n) i), lhs.2)

/-- Test (X+a)^n = X^n+a modulo n and X^r−1 by comparing all r coefficients. -/
def aksCyclicTest (n r a : ℕ) [NeZero r] : Bool := (aksCyclicRun n r a).1

/-- Number of cyclic convolutions performed during binary powering. -/
def aksConvolutions (n r a : ℕ) [NeZero r] : ℕ := (aksCyclicRun n r a).2

/-- A squaring and at most one further multiplication per bit below the leading bit. -/
theorem aksConvolutions_le_log2 (n r a : ℕ) [NeZero r] :
    aksConvolutions n r a ≤ 2 * n.log2 :=
  power_count (tabulate (linear (1 : ZMod r) (a : ZMod n))) n

/-- Every bit below the leading bit requires a squaring. -/
theorem log2_le_aksConvolutions (n r a : ℕ) [NeZero r] :
    n.log2 ≤ aksConvolutions n r a := by
  have aux (x : Vector (ZMod n) r) (e : ℕ) : e.log2 ≤ (power x e).2 := by
    induction e using Nat.strong_induction_on with
    | h e ih =>
      rw [Nat.log2_def]
      by_cases he : 2 ≤ e
      · have hh := ih (e / 2) (by omega)
        rw [if_pos he, power, if_neg (by omega : e ≠ 0), if_neg (by omega : e ≠ 1)]
        dsimp only
        split <;> dsimp only [step] <;> omega
      · rw [if_neg he]
        exact Nat.zero_le _
  exact aux (tabulate (linear (1 : ZMod r) (a : ZMod n))) n

/-- In particular the convolution count is at most twice the binary length. -/
theorem aksConvolutions_le (n r a : ℕ) [NeZero r] :
    aksConvolutions n r a ≤ 2 * (n.log2 + 1) :=
  (aksConvolutions_le_log2 n r a).trans (Nat.mul_le_mul_left 2 (Nat.le_succ _))

/-- The executable test agrees exactly with equality in the cyclic group algebra. -/
theorem aksCyclicTest_iff (n r a : ℕ) [NeZero r] :
    aksCyclicTest n r a = true ↔
      (AddMonoidAlgebra.single (1 : ZMod r) (1 : ZMod n) +
        (a : AddMonoidAlgebra (ZMod n) (ZMod r))) ^ n =
      (AddMonoidAlgebra.single (1 : ZMod r) (1 : ZMod n)) ^ n +
        (a : AddMonoidAlgebra (ZMod n) (ZMod r)) := by
  have hlin : Represents (tabulate (linear (1 : ZMod r) (a : ZMod n)))
      (AddMonoidAlgebra.single (1 : ZMod r) (1 : ZMod n) +
        (a : AddMonoidAlgebra (ZMod n) (ZMod r))) := by
    intro i
    rw [coeff_tabulate, linear_spec]
  have hp := power_spec hlin n
  unfold Represents at hp
  unfold aksCyclicTest aksCyclicRun
  dsimp only
  rw [decide_eq_true_eq, AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul, mul_one]
  simp only [hp, linear_spec]
  exact ⟨fun h ↦ AddMonoidAlgebra.ext h, fun h i ↦ by rw [h]⟩

/-- The trace length depends on the exponent alone, for any shifts and moduli. -/
theorem aksConvolutions_eq_modulus (n r r' a b : ℕ) [NeZero r] [NeZero r'] :
    aksConvolutions n r a = aksConvolutions n r' b := by
  have aux (x : Vector (ZMod n) r) (y : Vector (ZMod n) r') (e : ℕ) :
      (power x e).2 = (power y e).2 := by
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
  exact aux (tabulate (linear (1 : ZMod r) (a : ZMod n)))
    (tabulate (linear (1 : ZMod r') (b : ZMod n))) n

/-- At a fixed input and modulus, the trace length does not depend on the shift. -/
theorem aksConvolutions_eq (n r a b : ℕ) [NeZero r] :
    aksConvolutions n r a = aksConvolutions n r b :=
  aksConvolutions_eq_modulus n r r a b

/-- Every exponent greater than one requires at least one squaring. -/
theorem aksConvolutions_pos {n : ℕ} (hn : 1 < n) (r a : ℕ) [NeZero r] :
    0 < aksConvolutions n r a := by
  unfold aksConvolutions aksCyclicRun
  dsimp only
  rw [power, if_neg (by omega : n ≠ 0), if_neg hn.ne']
  dsimp only
  split <;> exact Nat.succ_pos _

end CompactDualSpectrum

#print axioms CompactDualSpectrum.aksCyclicTest_iff
#print axioms CompactDualSpectrum.aksConvolutions_le_log2
#print axioms CompactDualSpectrum.aksConvolutions_le

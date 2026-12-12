import PrimePeriodBasis
import PrimePeriodSeparation
import PrimeDigitProducts
import Mathlib.Algebra.CharP.Frobenius

/-!
# Frobenius on a Lenstra–Pomerance pseudofield

The cardinality and unit hypotheses force a spanning list. Its relation
for α^d gives a monic polynomial of degree d. After specialization to
characteristic p, all its roots are accounted for by the σ orbit. Hence
the p-th power acts on this orbit by one fixed translation.
-/

namespace CompactDualSpectrum

/-- Conditions (2.1)–(2.5) of Lenstra and Pomerance. Characteristic n
is supplied separately by the CharP instance in the theorems. -/
structure PeriodData (A : Type) [CommRing A] [Fintype A] (n d : ℕ) where
  σ : A ≃+* A
  α : A
  card : Fintype.card A ≤ n ^ d
  power : σ α = α ^ n
  cycle : (σ ^ d) α = α
  units : ∀ l : ℕ, l.Prime → l ∣ d → IsUnit ((σ ^ (d / l)) α - α)

namespace PeriodData

variable {A : Type} [CommRing A] [Fintype A] {n d : ℕ} (D : PeriodData A n d)
  {K : Type} [Field K]

theorem separated (hd : 0 < d) (f : A →+* K) :
    Function.Injective (fun i : Fin d => f ((D.σ ^ i.val) D.α)) :=
  lp_separation hd D.σ D.α D.power D.cycle D.units f

def point [NeZero d] (f : A →+* K) (i : ZMod d) : K := f ((D.σ ^ i.val) D.α)

theorem point_inj [NeZero d] (f : A →+* K) : Function.Injective (D.point f) := by
  intro i j h
  have hh := D.separated (NeZero.pos d) f
    (a₁ := ⟨i.val, i.val_lt⟩) (a₂ := ⟨j.val, j.val_lt⟩) h
  exact ZMod.val_injective d (congrArg Fin.val hh)

theorem point_cast [NeZero d] (f : A →+* K) (i : ℕ) :
    D.point f i = f ((D.σ ^ i) D.α) := by
  unfold point
  rw [ZMod.val_natCast, lp_pow_mod D.σ D.α D.cycle]

theorem point_law [NeZero d] (f : A →+* K) {a : ℕ}
    (ha : (D.α + a) ^ n = D.σ D.α + a) (i : ZMod d) :
    (D.point f i + a) ^ n = D.point f (i + 1) + a := by
  have he := congrArg (fun x => f ((D.σ ^ i.val) x)) ha
  simp only [map_pow, map_add, map_natCast] at he
  have hi : i + 1 = ((i.val + 1 : ℕ) : ZMod d) := by simp
  rw [hi, D.point_cast, pow_succ, RingAut.mul_apply]
  exact he

open Polynomial

private theorem roots_exhausted {x : Fin d → K} (hd : 0 < d) (hinj : Function.Injective x)
    {c : Fin d → ℕ} (hx : ∀ i, (x i) ^ d = ∑ j : Fin d, (c j : K) * (x i) ^ j.val)
    {y : K} (hy : y ^ d = ∑ j : Fin d, (c j : K) * y ^ j.val) :
    ∃ i, x i = y := by
  classical
  let Q : K[X] := ∑ j : Fin d, C (c j : K) * X ^ j.val
  let P := X ^ d - Q
  have hdQ : Q.natDegree ≤ d - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply le_trans (natDegree_C_mul_le _ _)
    rw [natDegree_X_pow]
    omega
  have hdP : P.natDegree = d := by
    unfold P
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    omega
  have hnP : P ≠ 0 := fun h => by rw [h, natDegree_zero] at hdP; omega
  have root (w : K) (hw : w ^ d = ∑ j : Fin d, (c j : K) * w ^ j.val) : w ∈ P.roots := by
    rw [mem_roots hnP, IsRoot.def]
    simp only [P, Q, eval_sub, eval_pow, eval_X, eval_finset_sum, eval_mul, eval_C, hw, sub_self]
  by_contra h
  let S := Finset.univ.image x
  have hyS : y ∉ S := by simpa [S] using h
  have hsub : (insert y S : Finset K).val ⊆ P.roots := by
    intro w hw
    change w ∈ insert y S at hw
    rcases Finset.mem_insert.mp hw with he | hw
    · exact he.symm ▸ root y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    exact root _ (hx i)
  have hu := card_le_degree_of_subset_roots hsub
  rw [Finset.card_insert_of_notMem hyS, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin, hdP] at hu
  omega

/-- Any residue field of characteristic p sees the p-Frobenius as a rotation.
The rotation and the field are proof objects, absent from the decision code. -/
theorem frobenius_rotation [NeZero d] [NeZero n] [CharP A n]
    {p : ℕ} [CharP K p] (hp : p.Prime) (f : A →+* K) :
    ∃ t : ZMod d, ∀ i : ZMod d, (D.point f i) ^ p = D.point f (i + t) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hd := NeZero.pos d
  obtain ⟨c, hc⟩ := period_span D.σ D.α D.card
    (fun _ _ g => D.separated hd g) (D.α ^ d)
  let x := fun i : Fin d => f ((D.σ ^ i.val) D.α)
  have hx (i : Fin d) : x i ^ d = ∑ j : Fin d, (c j : K) * (x i) ^ j.val := by
    have h := congrArg (fun y => f ((D.σ ^ i.val) y)) hc
    simpa only [x, map_pow, map_sum, map_mul, map_natCast] using h
  have hy : (f D.α ^ p) ^ d = ∑ j : Fin d, (c j : K) * (f D.α ^ p) ^ j.val := by
    have h := congrArg (fun y => frobenius K p (f y)) hc
    simpa only [map_pow, map_sum, map_mul, map_natCast, frobenius_def] using h
  obtain ⟨t, ht⟩ := roots_exhausted hd (D.separated hd f) hx hy
  refine ⟨(t.val : ZMod d), fun i => ?_⟩
  have hiter (m : ℕ) : (f ((D.σ ^ m) D.α)) ^ p = f ((D.σ ^ (m + t.val)) D.α) := by
    induction m with
    | zero => simpa only [zero_add, pow_zero, RingAut.one_apply] using ht.symm
    | succ m ih =>
      rw [Nat.succ_add, pow_succ D.σ m, RingAut.mul_apply, D.power, map_pow, map_pow,
        pow_right_comm, ih, pow_succ D.σ (m + t.val), RingAut.mul_apply, D.power,
        map_pow, map_pow]
  have he : i + (t.val : ZMod d) = ((i.val + t.val : ℕ) : ZMod d) := by simp
  rw [he, D.point_cast]
  exact hiter i.val

end PeriodData
end CompactDualSpectrum

#print axioms CompactDualSpectrum.PeriodData.point_inj
#print axioms CompactDualSpectrum.PeriodData.point_law
#print axioms CompactDualSpectrum.PeriodData.frobenius_rotation

namespace Concise.Front

universe u_1 u_2 u_5

theorem weak {R : Type u_1} [AddCommMonoid R] [PartialOrder R] [IsOrderedCancelAddMonoid R]
    {a b c d : R} (h : a ≤ b) (k : c ≤ d) : a+c ≤ b+d :=
  le_trans (IsOrderedAddMonoid.add_le_add_left a b h c)
    (IsOrderedAddMonoid.add_le_add_right c d k b)

theorem strict {R : Type u_1} [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    {a b c d : R} (h : a < b) (k : c < d) : a+c < b+d := by
  apply lt_of_not_ge
  intro bad
  have step := le_trans (IsOrderedAddMonoid.add_le_add_right c d (le_of_lt k) b) bad
  exact not_lt_of_ge (IsOrderedCancelAddMonoid.le_of_add_le_add_right _ _ _ step) h

theorem splitRadius {F : Type u_1} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {ε : F} (p : 0 < ε) : ∃ δ : F, 0 < δ ∧ δ + δ = ε := by
  have z : (0:F) < 1 := by
    apply lt_of_le_of_ne ZeroLEOneClass.zero_le_one
    intro e
    have b := mul_one ε
    rw [← e,mul_zero] at b
    exact (ne_of_gt p) b.symm
  have t := strict z z
  rw [zero_add] at t
  obtain ⟨r,hr⟩ : ∃ r : F, (1+1)*r=1 := ⟨_,Field.mul_inv_cancel _ (ne_of_gt t)⟩
  let δ := r * ε
  have h : δ + δ = ε := by
    calc
      δ + δ = (1+1)*δ := by rw [add_mul,one_mul]
      _ = ε := by unfold δ; rw [← mul_assoc,hr,one_mul]
  refine ⟨δ,lt_of_not_ge ?_,h⟩
  intro g
  have he := weak g g
  rw [h,zero_add] at he
  exact (not_lt_of_ge he) p

theorem negDiff {R : Type u_1} [Ring R] (x y : R) :
    -(x - y) = y - x := by
  rw [sub_eq_add_neg,sub_eq_add_neg,neg_add_rev,neg_neg]

theorem addDiff {R : Type u_1} [Ring R] (a b c d : R) :
    (a+b) - (c+d) = (a-c)+(b-d) := by
  rw [sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg,neg_add_rev,add_comm (-d)]
  rw [add_assoc,← add_assoc b,add_comm b (-c),add_assoc,add_assoc]

theorem squareOrder {F : Type u_1} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {x y : F} (a : 0 ≤ x) (b : x*x = y*y) : y ≤ x := by
  apply le_of_not_gt
  intro p
  have h := mul_lt_mul_of_pos_left p (lt_of_le_of_lt a p)
  have k : x*x ≤ y*x := by
    cases le_total x 0 with
    | inl hx =>
      have e := le_antisymm hx a
      rw [e,mul_zero,mul_zero]
    | inr hx =>
      by_cases q : x = 0
      · rw [q,mul_zero,mul_zero]
      · exact le_of_lt (mul_lt_mul_of_pos_right p (lt_of_le_of_ne hx (Ne.symm q)))
  rw [b] at k
  exact not_lt_of_ge k h

theorem negNorm {F : Type u_1} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {R : Type u_2} [Ring R] (v : R → F) [IsAbsoluteValue v] (x : R) : v (-x) = v x := by
  have h : v (-x) * v (-x) = v x * v x := by
    rw [← IsAbsoluteValue.abv_mul v,← IsAbsoluteValue.abv_mul v,neg_mul,mul_neg,neg_neg]
  exact le_antisymm (squareOrder (IsAbsoluteValue.abv_nonneg v x) h.symm)
    (squareOrder (IsAbsoluteValue.abv_nonneg v (-x)) h)

theorem symmetric {F : Type u_1} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {R : Type u_2} [Ring R] (v : R → F) [IsAbsoluteValue v] (x y : R) :
    v (x-y) = v (y-x) := by rw [← negDiff,negNorm v]

theorem closeSum {F : Type u_1} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {R : Type u_2} [Ring R] (v : R → F) [IsAbsoluteValue v]
    {ε δ : F} (q : δ+δ = ε) {x y : R} (a : v x < δ) (b : v y < δ) :
    v (x+y) < ε := by
  rw [← q]
  exact lt_of_le_of_lt (IsAbsoluteValue.abv_add v _ _) (strict a b)

theorem pairClose {F : Type u_1} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {R : Type u_2} [Ring R] {v : R → F} [IsAbsoluteValue v] {f : Nat → R}
    (h : IsCauSeq v f) {ε : F} (p : 0 < ε) :
    ∃ i, ∀ j, i ≤ j → ∀ k, i ≤ k → v (f j - f k) < ε := by
  obtain ⟨δ,q,e⟩ := splitRadius p
  obtain ⟨i,hi⟩ := h δ q
  refine ⟨i, fun j hj k hk => ?_⟩
  rw [← sub_add_sub_cancel (f j) (f i)]
  apply closeSum v e (hi j hj)
  rw [symmetric v]
  exact hi k hk

theorem sumCauchy : oldType% IsCauSeq.add := by
  intro F R f₁ f₂ f₃ r v iv a b ha hb ε p
  obtain ⟨δ,q,e⟩ := splitRadius p
  obtain ⟨i,hi⟩ := pairClose ha q
  obtain ⟨j,hj⟩ := pairClose hb q
  let k := i+j
  have ik : i ≤ k := Nat.le_add_right i j
  have jk : j ≤ k := Nat.le_add_left j i
  refine ⟨k, fun n hn => ?_⟩
  change v ((a n+b n)-(a k+b k)) < ε
  rw [addDiff]
  exact closeSum v e (hi n (Nat.le_trans ik hn) k ik) (hj n (Nat.le_trans jk hn) k jk)

theorem negCauchy : oldType% IsCauSeq.neg := by
  intro F R f₁ f₂ f₃ r v iv a ha ε p
  obtain ⟨i,hi⟩ := ha ε p
  refine ⟨i, fun j hj => ?_⟩
  change v (-a j - -a i) < ε
  have e : -a j - -a i = -(a j - a i) := by
    rw [negDiff,sub_eq_add_neg,neg_neg,add_comm,sub_eq_add_neg]
  rw [e,negNorm v]
  exact hi j hj

theorem pointwise : oldType% CauSeq.ofEq._proof_1 := by
  intro F R f₁ f₂ f₃ r v a b h ε p
  obtain ⟨i,hi⟩ := a.2 ε p
  refine ⟨i, fun j hj => ?_⟩
  rw [← h j,← h i]
  exact hi j hj

theorem difference : oldType% CauSeq.instSub._proof_1 := by
  intro F R f₁ f₂ f₃ r v iv a b i
  exact (sub_eq_add_neg (a i) (b i)).symm

theorem equivalent : oldType% CauSeq.equiv._proof_1 := by
  intro F R f₁ f₂ f₃ r v iv
  constructor
  · intro a ε p
    refine ⟨0,fun n _ => ?_⟩
    change v (a n - a n) < ε
    rw [sub_self,IsAbsoluteValue.abv_zero v]
    exact p
  · intro a b h ε p
    obtain ⟨i,hi⟩ := h ε p
    refine ⟨i,fun n hn => ?_⟩
    change v (b n - a n) < ε
    rw [symmetric v]
    exact hi n hn
  · intro a b c h₁ h₂ ε p
    obtain ⟨δ,q,e⟩ := splitRadius p
    obtain ⟨i,hi⟩ := h₁ δ q
    obtain ⟨j,hj⟩ := h₂ δ q
    refine ⟨i+j,fun n hn => ?_⟩
    change v (a n - c n) < ε
    rw [← sub_add_sub_cancel (a n) (b n)]
    exact closeSum v e (hi n (Nat.le_trans (Nat.le_add_right _ _) hn))
      (hj n (Nat.le_trans (Nat.le_add_left _ _) hn))

theorem signMax {R : Type u_1} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : R) (p : 0 ≤ x) : |x| = x := by
  have h := weak p (le_refl (-x))
  rw [zero_add,add_neg_cancel] at h
  exact le_antisymm (highBound (le_refl x) (le_trans h p)) (highLeft x (-x))

theorem flipMax {R : Type u_1} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : R) : |-x| = |x| := by
  change max (-x) (- -x) = max x (-x)
  rw [neg_neg]
  exact le_antisymm (highBound (highRight _ _) (highLeft _ _))
    (highBound (highRight _ _) (highLeft _ _))

theorem signCase {R : Type u_1} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : R) : 0 ≤ x ∨ 0 ≤ -x := by
  cases le_total 0 x with
  | inl h => exact .inl h
  | inr h =>
    have e := weak h (le_refl (-x))
    rw [zero_add,add_neg_cancel] at e
    exact .inr e

theorem absProduct {R : Type u_1} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (x y : R) : |x*y| = |x| * |y| := by
  have pos (a b : R) (p : 0 ≤ a) (q : 0 ≤ b) : |a*b| = |a| * |b| := by
    have r : 0 ≤ a*b := by
      by_cases ea : 0 = a
      · rw [← ea,zero_mul]
      by_cases eb : 0 = b
      · rw [← eb,mul_zero]
      exact le_of_lt (mul_pos (lt_of_le_of_ne p ea) (lt_of_le_of_ne q eb))
    rw [signMax _ r,signMax _ p,signMax _ q]
  have right (a : R) (p : 0 ≤ a) : |a*y| = |a| * |y| := by
    cases signCase y with
    | inl h => exact pos _ _ p h
    | inr h =>
      have k := pos a (-y) p h
      rw [mul_neg,flipMax,flipMax] at k
      exact k
  cases signCase x with
  | inl h => exact right x h
  | inr h =>
    have k := right (-x) h
    rw [neg_mul,flipMax,flipMax] at k
    exact k

theorem absolute : oldType% IsAbsoluteValue.abs_isAbsoluteValue := by
  intro R r o i
  constructor
  · intro x
    cases signCase x with
    | inl h => exact le_trans h (highLeft x (-x))
    | inr h => exact le_trans h (highRight x (-x))
  · intro x
    constructor
    · intro h
      cases signCase x with
      | inl p => exact (signMax x p).symm.trans h
      | inr p =>
        have g := ((signMax _ p).symm.trans (flipMax x)).trans h
        exact (neg_neg x).symm.trans ((congrArg Neg.neg g).trans neg_zero)
    · intro h
      rw [h]
      exact signMax 0 (le_refl _)
  · intro x y
    change max (x+y) (-(x+y)) ≤ max x (-x) + max y (-y)
    rw [neg_add_rev,add_comm (-y)]
    exact highBound (weak (highLeft _ _) (highLeft _ _)) (weak (highRight _ _) (highRight _ _))
  · exact absProduct

end Concise.Front

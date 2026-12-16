namespace Concise.Front

universe u_1
attribute [local instance 2500] DivInvMonoid.toInv DivisionRing.toDivInvMonoid

section
variable {F : Type u_1} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
         (v : F → F) [IsAbsoluteValue v]

omit [IsStrictOrderedRing F] in
theorem aboveMin {x δ : F} (p : 0 < δ) (h : δ ≤ v x) : x ≠ 0 := by
  intro e
  rw [e,IsAbsoluteValue.abv_zero v] at h
  exact not_lt_of_ge h p

omit [IsStrictOrderedRing F] in
theorem invScale {x y : F} (p : x ≠ 0) (q : y ≠ 0) :
    v (x⁻¹ - y⁻¹) * v x * v y = v (y - x) := by
  rw [← IsAbsoluteValue.abv_mul v, ← IsAbsoluteValue.abv_mul v, mul_assoc, sub_mul]
  have a : x⁻¹ * (x*y) = y := by
    rw [← mul_assoc, mul_comm x⁻¹, Field.mul_inv_cancel _ p, one_mul]
  have b : y⁻¹ * (x*y) = x := by
    rw [mul_comm x y, ← mul_assoc, mul_comm y⁻¹, Field.mul_inv_cancel _ q, one_mul]
  rw [a,b]

theorem growProduct {x y a b : F} (p : 0 < x) (q : 0 < y) (hx : x ≤ a) (hy : y ≤ b) :
    x*y ≤ a*b := by
  by_cases u : x=a
  · subst a
    by_cases w : y=b
    · subst b; exact le_refl _
    exact le_of_lt (mul_lt_mul_of_pos_left (lt_of_le_of_ne hy w) p)
  have h := mul_lt_mul_of_pos_right (lt_of_le_of_ne hx u) q
  by_cases w : y=b
  · subst b; exact le_of_lt h
  exact le_of_lt (lt_trans h (mul_lt_mul_of_pos_left (lt_of_le_of_ne hy w) (lt_of_lt_of_le p hx)))

theorem reciprocalCauchy {a : CauSeq F v} {δ : F} {k : Nat} (p : 0<δ)
    (h : ∀ n, k ≤ n → δ ≤ v (a n)) : IsCauSeq v (fun n => (a n)⁻¹) := by
  intro ε e
  obtain ⟨m,t⟩ := pairClose a.2 (mul_pos (mul_pos e p) p)
  have km := Nat.le_add_right k m
  have mk := Nat.le_add_left m k
  refine ⟨k+m,fun n hn => ?_⟩
  have x := h n (Nat.le_trans km hn)
  have y := h _ km
  apply lt_of_not_ge
  intro bad
  have low := growProduct (mul_pos e p) p (growProduct e p bad x) y
  rw [invScale v (aboveMin v p x) (aboveMin v p y)] at low
  exact not_lt_of_ge low (t _ mk _ (Nat.le_trans mk hn))

/-- A specific radius was given. The Cauchy bound there suffices
    to obtain a uniform gap when one late value is too large. -/
theorem fixedGap (a : CauSeq F v) {ε : F} (p : 0<ε)
    (no : ∀ δ, 0<δ → ∀ k, (∀ n, k ≤ n → δ ≤ v (a n)) → False) :
    ∃ k, ∀ n, k ≤ n → v (a n) < ε := by
  obtain ⟨δ,d,e⟩ := splitRadius p
  obtain ⟨k,t⟩ := pairClose a.2 d
  refine ⟨k,fun n hn => lt_of_not_ge ?_⟩
  intro bad
  apply no δ d k
  intro m hm
  apply le_of_not_gt
  intro small
  have bound := closeSum v e (t n hn m hm) small
  rw [sub_add_cancel] at bound
  exact not_lt_of_ge bad bound

end

end Concise.Front

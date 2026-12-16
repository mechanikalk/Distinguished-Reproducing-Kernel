namespace Concise.Front

attribute [-instance] Rat.instDenselyNormedField Rat.instNormedField
attribute [local instance 3000] CommRing.toRing Rat.commRing

theorem sqAbs (a : Rat) : |a| * |a| = a*a := by
  cases signCase a with
  | inl h => rw [signMax _ h]
  | inr h => rw [← flipMax a,signMax _ h,neg_mul,mul_neg,neg_neg]

theorem sqPos (a : Rat) : 0 ≤ a*a := by
  rw [← sqAbs,← absProduct]
  exact IsAbsoluteValue.abv_nonneg abs _

theorem normGap {δ a b : Rat} (p : 0 < δ) (q : δ ≤ |a|) :
    δ*δ ≤ |a*a + b*b| := by
  have h := growProduct p p q q
  rw [sqAbs] at h
  have t := weak h (sqPos b)
  rw [add_zero] at t
  exact le_trans t (highLeft _ _)

/-- A witness is a pair of rational Cauchy sequences. The two equations
    use the original equivalence relation directly. -/
def rawInverse (a b : Sequences) : Prop :=
  ∃ c d : Sequences, a*c + -(b*d) ≈ 1 ∧ a*d+b*c ≈ 0

theorem inverseGap {a b : Sequences} {δ : Rat} {k : Nat} (p : 0 < δ)
    (q : ∀ n, k ≤ n → δ ≤ |a n * a n + b n * b n|) :
    rawInverse a b := by
  let s : Sequences := a*a + b*b
  let t : Sequences := ⟨_,reciprocalCauchy abs p (a:=s) q⟩
  refine ⟨a*t,-(b*t),eventual _ _ k ?_,eventual _ _ k ?_⟩
  · intro n hn
    change a n * (a n * t n) + -(b n * -(b n * t n)) = 1
    rw [mul_neg,neg_neg,← mul_assoc,← mul_assoc,← add_mul]
    exact Field.mul_inv_cancel (s n) (aboveMin abs p (q n hn))
  · intro n _
    change a n * -(b n * t n) + b n * (a n * t n) = 0
    rw [mul_neg,← mul_assoc,← mul_assoc,mul_comm (b n) (a n),neg_add_cancel]

theorem noRawInverse (a b : Sequences) : ¬rawInverse a b ↔ a ≈ 0 ∧ b ≈ 0 := by
  constructor
  · intro no
    constructor
    · apply vanishIff.mpr
      intro ε e
      apply fixedGap abs a e
      intro δ p k q
      exact no (inverseGap (k:=k) (mul_pos p p) (fun n h => normGap p (q n h)))
    · apply vanishIff.mpr
      intro ε e
      apply fixedGap abs b e
      intro δ p k q
      apply no
      apply inverseGap (k:=k) (mul_pos p p)
      intro n h
      rw [add_comm]
      exact normGap p (q n h)
  rintro ⟨x,y⟩ ⟨c,d,u,_⟩
  apply discriminate
  apply Setoid.trans (Setoid.symm u)
  apply vanishIff.mpr
  exact sumVanishes (leftVanishes c (vanishIff.mp x))
    (minusVanishes (leftVanishes d (vanishIff.mp y)))

/-- Existence of an inverse is exactly positive separation of the squared
    norm from zero along a tail. No representative selection is needed. -/
theorem exactInverseGap (a b : Sequences) : rawInverse a b ↔
    ∃ δ : Rat, 0 < δ ∧ ∃ k : Nat, ∀ n, k ≤ n → δ ≤ |a n * a n + b n * b n| := by
  constructor
  · rintro ⟨c,d,u,_⟩
    have pos : (0:Rat) < 1 := rfl
    obtain ⟨half,p,h⟩ := splitRadius pos
    obtain ⟨small,q,t⟩ := splitRadius p
    obtain ⟨k,e⟩ := (Setoid.symm u) half p
    obtain ⟨C,hc⟩ := allBound c
    obtain ⟨D,hd⟩ := allBound d
    have pc : 0 < C := lt_of_le_of_lt (IsAbsoluteValue.abv_nonneg abs _) (hc 0)
    let M := max C D
    have pm : 0 < M := lt_of_lt_of_le pc (highLeft _ _)
    obtain ⟨r,s,g⟩ := scaledRadius pm q
    refine ⟨r*r,mul_pos s s,k,fun n kn => ?_⟩
    cases lt_or_ge |a n| r with
    | inr ha => exact normGap s ha
    | inl ha =>
      cases lt_or_ge |b n| r with
      | inr hb =>
        rw [add_comm]
        exact normGap s hb
      | inl hb =>
        have ac : |a n * c n| < small := by
          rw [absProduct,mul_comm]
          exact smallFactor (le_trans (le_of_lt (hc n)) (highLeft C D)) pm
            (IsAbsoluteValue.abv_nonneg abs _) ha g
        have bd : |-(b n * d n)| < small := by
          rw [flipMax,absProduct,mul_comm]
          exact smallFactor (le_trans (le_of_lt (hd n)) (highRight C D)) pm
            (IsAbsoluteValue.abv_nonneg abs _) hb g
        have y : |1 - (a n * c n + -(b n * d n))| < half := e _ kn
        have impossible := closeSum abs h y (closeSum abs t ac bd)
        rw [sub_add_cancel,signMax _ (le_of_lt pos)] at impossible
        exact (not_lt_of_ge (le_refl _) impossible).elim
  · rintro ⟨δ,p,k,q⟩
    exact inverseGap p q

end Concise.Front

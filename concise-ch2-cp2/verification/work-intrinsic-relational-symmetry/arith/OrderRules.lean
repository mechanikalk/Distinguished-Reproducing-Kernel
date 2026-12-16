namespace Concise.Front

theorem readLe {x y : Rat} {a b : Int} {d : Nat} (p : 0<d)
    (h : Shows x a d) (k : Shows y b d) : x ≤ y ↔ a ≤ b := by
  unfold Shows at h k
  apply Iff.trans ((leCross x y).trans (weighted p).symm)
  rw [permute x.num,permute y.num,h,k,intAssoc,intAssoc,
      exchange (↑y.den:Int),← castProduct]
  exact weighted (Nat.mul_pos x.den_pos y.den_pos)

theorem readLt {x y : Rat} {a b : Int} {d : Nat} (p : 0<d)
    (h : Shows x a d) (k : Shows y b d) : x < y ↔ a < b := by
  exact (strictOrder x y).trans ((and_congr (readLe p h k) (not_congr (readLe p k h))).trans strictByWeak.symm)

theorem intShift {x y a : Int} : x+a ≤ y+a ↔ x ≤ y := by
  refine leWitness.trans (Iff.trans ?_ leWitness.symm)
  constructor
  · rintro ⟨n,t⟩
    rw [combine,intSwapSum a,← combine] at t
    exact ⟨n,unshift t⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n,by rw [combine,intSwapSum (↑n:Int),combine]⟩

theorem stableShift (x y z : Rat) : x+z ≤ y+z ↔ x ≤ y := by
  have p := Nat.mul_pos (Nat.mul_pos x.den_pos y.den_pos) z.den_pos
  have u := scale (scale (base x) y.den) z.den
  have v := scale (sameDen x y) z.den
  have w := scale (base z) (x.den*y.den)
  rw [Nat.mul_comm z.den] at w
  exact (readLe p (showSum u w) (showSum v w)).trans (intShift.trans (readLe p u v).symm)

theorem ratScaled {x y a : Rat} (p : 0<a) (h : x<y) : x*a < y*a := by
  have b := (readLt a.den_pos (showZero _) (base a)).mp p
  obtain ⟨m,r,k⟩ := ltWitness.mp b
  rw [shiftZero] at k
  have u := scale (base x) y.den
  have v := sameDen x y
  have t := Nat.mul_pos x.den_pos y.den_pos
  apply (readLt (Nat.mul_pos t a.den_pos) (showProduct u (base a)) (showProduct v (base a))).mpr
  rw [k]
  apply (strictWeighted r).mpr
  exact (readLt t u v).mp h

theorem intRepresentation (x : Rat) : x = Rat.ofInt x.num / Rat.ofInt (↑x.den : Int) := by
  let w := Rat.ofInt (↑x.den : Int)
  have e : (w⁻¹).num=1 ∧ (w⁻¹).den=x.den := by
    change (Rat.inv (Rat.ofInt (↑x.den : Int))).num=1 ∧ (Rat.inv (Rat.ofInt (↑x.den : Int))).den=x.den
    generalize h : x.den = d
    have q := x.den_pos
    rw [h] at q
    cases d with
    | zero => exact False.elim (Nat.lt_irrefl _ q)
    | succ n =>
      delta Rat.inv
      have a : ¬ (Rat.ofInt (↑(n+1):Int)).num < 0 := fun k => Nat.not_lt_zero _ (bothPositive k)
      have b : (Rat.ofInt (↑(n+1):Int)).num > 0 := of_decide_eq_true (positiveTest n)
      rw [dif_neg a,dif_pos b]
      exact ⟨rfl,rfl⟩
  have u := productBase (Rat.ofInt x.num) (w⁻¹)
  rw [e.1,e.2,rightUnit] at u
  change Shows _ x.num (1*x.den) at u
  rw [Nat.one_mul] at u
  exact unique x.den_pos (base x) u

theorem addOneRat (n : Nat) :
    Rat.ofInt (↑(n+1):Int) = Rat.ofInt (↑n:Int) + 1 := by
  have t := showSum (base (Rat.ofInt (↑n:Int))) (showOne 1)
  exact unique (Nat.succ_pos 0) (base _) t

theorem addOneProduct (n : Nat) (x : Rat) :
    Rat.ofInt (↑(n+1):Int) * x = Rat.ofInt (↑n:Int)*x + x := by
  rw [addOneRat,distributive,unitTimes]

end Concise.Front

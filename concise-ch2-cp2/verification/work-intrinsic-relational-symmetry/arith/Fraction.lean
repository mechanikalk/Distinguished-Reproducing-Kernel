namespace Concise.Front

def Shows (x : Rat) (n : Int) (d : Nat) : Prop := x.num * ↑d = n * ↑x.den

theorem base (a : Rat) : Shows a a.num a.den := rfl

theorem castProduct (a b : Nat) : (↑(a*b):Int) = ↑a*↑b := rfl

theorem scale {x : Rat} {n : Int} {d : Nat} (h : Shows x n d) (k : Nat) :
    Shows x (n*↑k) (d*k) := by
  unfold Shows at h ⊢
  rw [castProduct,← intAssoc,h,permute n]

theorem scaled {x : Rat} {n : Int} {d : Nat} (k : Nat)
    (a : x.num*↑k=n) (b : x.den*k=d) : Shows x n d :=
  a ▸ b ▸ scale (base x) k

theorem transfer {x : Rat} {n m : Int} {d e : Nat} (h : Shows x n d)
    (p : 0<d) (k : n*↑e=m*↑d) : Shows x m e := by
  unfold Shows at h ⊢
  apply mulEqual p
  rw [permute x.num,h,permute n,k,permute m]

theorem compareDen {x y : Rat} (h : x.num*↑y.den=y.num*↑x.den) : x.den ≤ y.den := by
  have e := congrArg Int.natAbs h
  rw [intAbsMul,intAbsMul,absCast,absCast] at e
  apply dvdBound y.den_pos
  apply dropCoprime x.reduced
  · rw [e,Nat.mul_comm]
    exact ⟨_, rfl⟩
  · exact ⟨1, (Nat.mul_one _).symm⟩

theorem equivalentFractions {x y : Rat} (h : x.num*↑y.den=y.num*↑x.den) : x=y := by
  have e := Nat.le_antisymm (compareDen h) (compareDen h.symm)
  rw [e] at h
  exact sameRat (mulEqual y.den_pos h) e

theorem unique {x y : Rat} {n : Int} {d : Nat} (p : 0<d)
    (h : Shows x n d) (k : Shows y n d) : x=y :=
  equivalentFractions (transfer h p (Eq.symm k))

theorem quotientRight {d n : Nat} (p : 0 < d) (h : d ∣ n) : n/d*d=n :=
  (Nat.mul_comm _ _).trans (exactQuotient p h)

theorem productBase (a b : Rat) : Shows (a*b) (a.num*b.num) (a.den*b.den) := by
  apply scaled (a.num.natAbs.gcd b.den * b.num.natAbs.gcd a.den)
  · rw [numTimes,castProduct,fourMul,rewriteAbs _ _ b.den_nz,rewriteAbs _ _ a.den_nz]
  · rw [denTimes,Nat.mul_comm (a.num.natAbs.gcd b.den),assoc,← assoc (b.den / _),
        Nat.mul_comm (b.den / _),assoc (b.num.natAbs.gcd a.den),
        quotientRight (gcdPos b.den_nz) (euclidDvd _ _).2,← assoc,
        quotientRight (gcdPos a.den_nz) (euclidDvd _ _).2]

theorem rawMaybe (n : Int) (d g : Nat) (p : g ≠ 0) {a b c e} :
    Shows (Rat.maybeNormalize n d (n.natAbs.gcd g) a b c e) n d := by
  unfold Rat.maybeNormalize
  by_cases h : n.natAbs.gcd g = 1
  · rw [dif_pos h]; rfl
  · rw [dif_neg h]
    exact scaled (n.natAbs.gcd g) (rewriteAbs _ _ p) (quotientRight (gcdPos p) b)

theorem additionBase (a b : Rat) :
    Shows (a+b) (a.num*↑b.den + b.num*↑a.den) (a.den*b.den) := by
  by_cases p : a.den.gcd b.den = 1
  · obtain ⟨u,v⟩ := sumWhenReduced a b p
    unfold Shows
    rw [u,v]
  · change Shows (Rat.add a b) _ _
    delta Rat.add
    dsimp only
    rw [dif_neg p]
    have e := gcdPos (a:=a.den) b.den_nz
    have h := quotientRight e (euclidDvd a.den b.den).1
    have k := quotientRight e (euclidDvd a.den b.den).2
    have f : (a.num*↑(b.den / a.den.gcd b.den) + b.num*↑(a.den / a.den.gcd b.den)) *
        ↑(a.den.gcd b.den) = a.num*↑b.den + b.num*↑a.den := by
      rw [distR,intAssoc,intAssoc,← castProduct,← castProduct,k,h]
    have t : a.den / a.den.gcd b.den * b.den * a.den.gcd b.den = a.den*b.den := by
      rw [assoc,Nat.mul_comm b.den,← assoc,h]
    rw [← f,← t]
    exact scale (rawMaybe _ _ _ (Nat.ne_of_gt e)) _

theorem showProduct {x y : Rat} {a b : Int} {d e : Nat}
    (h : Shows x a d) (k : Shows y b e) : Shows (x*y) (a*b) (d*e) := by
  apply transfer (productBase x y) (Nat.mul_pos x.den_pos y.den_pos)
  unfold Shows at h k
  rw [castProduct,castProduct,fourMul,h,k,fourMul]

theorem showSum {x y : Rat} {a b : Int} {d : Nat}
    (h : Shows x a d) (k : Shows y b d) : Shows (x+y) (a+b) d := by
  apply transfer (additionBase x y) (Nat.mul_pos x.den_pos y.den_pos)
  unfold Shows at h k
  rw [castProduct,distR,permute x.num,permute y.num,h,k,intAssoc,intAssoc,
      exchange (↑y.den:Int),distR]

theorem showNegative {x : Rat} {a : Int} {d : Nat} (h : Shows x a d) : Shows (-x) (-a) d := by
  change -x.num * ↑d = -a * ↑x.den
  rw [negProd,negProd]; exact congrArg Neg.neg h

theorem showZero (d : Nat) : Shows 0 0 d := by
  change (0:Int)*↑d=0*1
  rw [zeroProduct,zeroProduct]

theorem showOne (d : Nat) : Shows 1 ↑d d := by
  change (1:Int)*↑d=↑d*1
  exact exchange _ _

end Concise.Front

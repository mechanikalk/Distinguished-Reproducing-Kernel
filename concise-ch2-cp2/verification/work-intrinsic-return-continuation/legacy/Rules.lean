set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
attribute [-instance] GroupWithZero.toDivisionMonoid
namespace Concise.Front.Filter
universe u v u_1 u_2 u_3

-- INSERT TERMS

theorem falsePair (law : t001.{u}) {A : Type u} {x y : A} (h : x ≠ y) :
    (x=y) = False := by
  letI : Zero A := ⟨y⟩
  exact @law A inferInstance ⟨x⟩ ⟨h⟩

/-- Constant multiplication works because a product can never be zero.
    This gives the converse even though the carrier has no algebraic laws. -/
theorem recover (law : t004.{u}) : t001.{u} := by
  intro A z n ne
  letI : Mul A := ⟨fun _ _ => 2⟩
  have h : (2:A) ≠ 0 := NeZero.ne _
  letI : NoZeroDivisors A := ⟨fun {_ _} e => (h e).elim⟩
  exact @law A inferInstance z inferInstance 2 2 h h

theorem three (law : t001.{u}) : t002.{u} :=
  fun {_} [_] [_] [_] => falsePair law (NeZero.ne _)

theorem four (law : t001.{u}) : t003.{u} :=
  fun {_} [_] [_] [_] => falsePair law (NeZero.ne _)

theorem product (law : t001.{u}) : t004.{u} := by
  intro M _ _ _ a b ha hb
  exact falsePair law (fun e => (NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero e).elim ha hb)

theorem power (law : t001.{u}) : t005.{u} := by
  intro M _ a _ n ha
  exact falsePair law (fun z => ha (IsReduced.eq_zero _ ⟨n,z⟩))

theorem notOneZero {G : Type u_1} [GroupWithZero G] : (1:G) ≠ 0 := by
  intro collapse
  obtain ⟨x,y,ne⟩ := Nontrivial.exists_pair_ne (α := G)
  have bot (a : G) : a = 0 :=
    (MulOneClass.one_mul a).symm.trans ((congrArg (fun b => b*a) collapse).trans
      (MulZeroClass.zero_mul a))
  exact ne ((bot x).trans (bot y).symm)

theorem invNZ {G : Type u_1} [GroupWithZero G] {x : G} (nx : x ≠ 0) : x⁻¹ ≠ 0 := by
  intro z
  exact notOneZero ((GroupWithZero.mul_inv_cancel x nx).symm.trans
    ((congrArg (fun b => x*b) z).trans (MulZeroClass.mul_zero _)))

theorem mulNZ {G : Type u_1} [GroupWithZero G] {x y : G}
    (nx : x ≠ 0) (ny : y ≠ 0) : x*y ≠ 0 := by
  intro z
  apply nx
  calc
    x = x * 1 := (MulOneClass.mul_one _).symm
    _ = x * (y * y⁻¹) := congrArg _ (GroupWithZero.mul_inv_cancel _ ny).symm
    _ = x*y*y⁻¹ := (Semigroup.mul_assoc _ _ _).symm
    _ = 0 := (congrArg (fun b => b*y⁻¹) z).trans (MulZeroClass.zero_mul _)

theorem natZpowNZ {G : Type u_1} [GroupWithZero G] {x : G} (nx : x ≠ 0)
    (n : Nat) : x ^ (Int.ofNat n) ≠ 0 := by
  induction n with
  | zero => exact fun z => notOneZero ((DivInvMonoid.zpow_zero' x).symm.trans z)
  | succ n ih => exact fun z => mulNZ ih nx ((DivInvMonoid.zpow_succ' n x).symm.trans z)


theorem zpower (law : t001.{u}) : t006.{u} := by
  intro M _ a n ha
  apply falsePair law
  cases n with
  | ofNat n => exact natZpowNZ ha n
  | negSucc n =>
    exact fun z => invNZ (natZpowNZ ha n.succ) ((DivInvMonoid.zpow_neg' n a).symm.trans z)

theorem cast (law : t001.{u}) : t007.{u} := by
  intro R _ _ n
  apply falsePair law
  intro z
  have hz : (n.succ : R) = ((0:Nat) : R) :=
    (AddMonoidWithOne.natCast_succ n).trans (z.trans AddMonoidWithOne.natCast_zero.symm)
  exact Nat.noConfusion (CharZero.cast_injective hz)

theorem productNonzero (disj : t079.{u}) (neg : t042) : t015.{u} := by
  intro M _ _ a b
  exact (congrArg Not (@disj M _ _ a b)).trans (@neg _ _)

theorem cons (append : t040.{u}) (singleton : t046.{u}) : t049.{u} := by
  intro A b l a
  exact (@append A a [b] l).trans (congrArg (fun P => P ∨ a ∈ l) (@singleton A a b))

theorem starNonzero (law : t001.{0}) (d : t111.{0}) : t016.{0} := by
  intro R _ _ x
  have z : star (0:R) = 0 := by
    have hz : star (star (0:R) + 0) = star (star (0:R)) :=
      congrArg star (AddZeroClass.add_zero _)
    rw [star_add,star_involutive,AddZeroClass.zero_add] at hz
    exact hz
  apply divisionEquality d
  intro no
  have nx : x ≠ 0 := by
    intro hx
    have sx := (congrArg star hx).trans z
    exact no (congrArg Not ((congrArg (fun a => (a:R)=0) sx).trans
      (congrArg (fun a => (a:R)=0) hx).symm))
  have ns : star x ≠ 0 := fun h =>
    nx ((star_involutive x).symm.trans ((congrArg star h).trans z))
  exact no (congrArg Not ((falsePair law ns).trans (falsePair law nx).symm))

-- INSERT SUMMARY
end Concise.Front.Filter

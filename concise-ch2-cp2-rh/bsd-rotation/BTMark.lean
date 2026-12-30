import BTLive

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- Take the coefficient at p. Test the difference between
    one plus the index and this coefficient for divisibility by q. -/
def BTMark (Q : X → X → Prop) (e o q p d : X) : Prop :=
  ∃ c t r b, hs_cube Q e o d c ∧ BXProduct Q e o c p t ∧
    IntrinsicSum Q e p r ∧ IntrinsicSum Q b t r ∧ CountDvd Q e o q b

theorem bt_at (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pn : ¬ SameRow Q p n) (pq : ¬ SameRow Q p q)
    (pd : ¬ CountDvd Q e o p d) (counts : BYCounts Q e o i n q d c)
    (total : BQCount Q e o p c N) (ep : IntrinsicSum Q e p R) :
    ∀ t, BXProduct Q e o c p t ↔ IntrinsicSum Q N t R := by
  obtain ⟨crit,⟨_,_,r,b,_,v,_,_,_,hb,_,unique,pr,_,bv,_⟩,_⟩ := counts.2.2 p hp
  have good := fun hit => (crit.mp hit).elim pn (fun h => h.elim pq pd)
  have bN := unique N total
  have rR := (an_group w).single pr ep
  have Nv := (ag_rows w bN am_refl rR).mp bv
  have rule := counts.2.1.1
  have rp := cd_axis w hp.1
  have rv := az_diff_axis w (cd_axis w hb) (an_sum_axis w am_unit rp pr) bv
  have pe : ¬ CountDvd Q e o p e := by
    rintro ⟨_,hx,px⟩
    exact hp.2.2.1 (factor_one w hp.1 hx px).1
  have step := ((rule.2 p hp).2 good N R v total ep Nv).1 e e p v
    (rule.1 e e am_refl am_refl) (am_one_right w rp) pe (am_one_right w rv)
  intro t
  constructor
  · intro prod
    have vt := by_unique w (fun l hl => (counts.2.2 l hl).2.1) step prod
    exact (ag_rows w am_refl vt am_refl).mp Nv
  exact fun Nt => bx_move w step am_refl ((an_group w).cancel Nv Nt am_refl)

/-- The grid count and the prime coefficient recover the same square
    test. No square test appears in the definition of the mark. -/
theorem bt_mark (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (prime : CountPrime Q e o n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j)
    (hp : CountPrime Q e o p) (pn : ¬ SameRow Q p n) (pq : ¬ SameRow Q p q)
    (spin : BTSpin Q e o p h)
    (hd : rc_count Q e o d) (pd : ¬ CountDvd Q e o p d) :
    BTMark Q e o q p d ↔ BTRoot Q e o p d := by
  constructor
  · rintro ⟨c,t,r,b,cube,prod,ep,bt,qb⟩
    have counts := by_counts w hi prime two en nn hd cube
    obtain ⟨_,_,_,N,_,_,_,_,total,_⟩ := (counts.2.2 p hp).2.1
    have Nt := (bt_at w hp pn pq pd counts total ep t).mp prod
    exact (bt_decide w two en hp pn spin hd pd cube total).mp
      (cd_move w qb am_refl ((an_group w).cancel (an_swap w bt) (an_swap w Nt) am_refl))
  intro root
  obtain ⟨l,hl,dd⟩ := cd_mul w hd hd
  obtain ⟨c,_,dl⟩ := cd_mul w hd hl
  have cube : hs_cube Q e o d c := ⟨l,dd,dl⟩
  have counts := by_counts w hi prime two en nn hd cube
  obtain ⟨_,_,R,N,_,T,_,_,total,_,_,_,ep,_,NT,_⟩ := (counts.2.2 p hp).2.1
  exact ⟨c,T,R,N,cube,(bt_at w hp pn pq pd counts total ep T).mpr NT,ep,NT,
    (bt_decide w two en hp pn spin hd pd cube total).mpr root⟩

#print axioms BTMark
#print axioms bt_at
#print axioms bt_mark
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

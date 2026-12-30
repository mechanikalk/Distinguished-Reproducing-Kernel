import OPSoloMarks

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- Given prime values past every bound, any positive number of
    marks can be chosen with the simultaneous reading absent. -/
theorem op_solo_forward (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d) :
    (∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) →
    (∀ b H, rc_count Q e o b → rc_count Q e o H → (¬ SameRow Q H o) →
      ∃ S v, OPRowProduct Q e o S H v ∧
        (∀ p, S p → ∃ q, OPNestRead Q e o d b p q ∧ OPClean Q e o q) ∧
        (∀ p r q i, S p → S r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
          (¬ SameRow Q p r) → CountCoprime Q e o q i) ∧ ¬ OPSoloWindow Q e o d v S) := by
  intro many b H hb hH nH
  obtain ⟨S,v,prod,read⟩ := op_nest_prime w two many hb hH
  obtain ⟨p,sp⟩ := op_crowd_row prod nH
  have clean : OPClean Q e o e := by
    intro c s hc cc se
    obtain ⟨j,hj,cj⟩ := cd_trans w (show CountDvd Q e o c s from ⟨c,hc.1,cc⟩) se
    exact hc.2.2.1 (factor_one w hc.1 hj cj).1
  refine ⟨S,v,prod,fun r sr => ⟨e,read r sr,clean⟩,?_,op_solo_miss w ⟨p,sp,read p sp⟩⟩
  intro r t q i sr _ rq _ _ c hc cq _
  obtain ⟨j,hj,cj⟩ := cd_move w cq am_refl (op_nest_same w two am_refl rq (read r sr))
  exact (factor_one w hc hj cj).1

/-- For the converse use the failure of the simultaneous reading
    to choose an actual input past the specified bound. -/
theorem op_solo_back (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d) :
    (∀ b H, rc_count Q e o b → rc_count Q e o H → (¬ SameRow Q H o) →
      ∃ S v, OPRowProduct Q e o S H v ∧
        (∀ p, S p → ∃ q, OPNestRead Q e o d b p q ∧ OPClean Q e o q) ∧
        (∀ p r q i, S p → S r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
          (¬ SameRow Q p r) → CountCoprime Q e o q i) ∧ ¬ OPSoloWindow Q e o d v S) →
    (∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) := by
  intro test b hb
  obtain ⟨S,v,prod,pick,apart,no⟩ := test b e hb (count_one w) (am_one_live w)
  obtain ⟨p,_,hp,one,x,a,n,hx,bx,_,xp,xx,ae,pe⟩ := (op_solo_marks w two prod pick apart).1.mpr no
  have nx : ¬ SameRow Q x o := fun xo =>
    read_no_back w bx ⟨b,hb,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
  exact ⟨x,a,n,hx,bx,xx,ae,(op_large w hx nx xx ae hp xp one pe).2.2.2.mpr am_refl⟩

/-- Exact criterion for unbounded prime values. The additional
    absence requirement is separate from family existence. -/
theorem op_solo_landau (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d) :
    (∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) ↔
    (∀ b H, rc_count Q e o b → rc_count Q e o H → (¬ SameRow Q H o) →
      ∃ S v, OPRowProduct Q e o S H v ∧
        (∀ p, S p → ∃ q, OPNestRead Q e o d b p q ∧ OPClean Q e o q) ∧
        (∀ p r q i, S p → S r → OPNestRead Q e o d b p q → OPNestRead Q e o d b r i →
          (¬ SameRow Q p r) → CountCoprime Q e o q i) ∧ ¬ OPSoloWindow Q e o d v S) := by
  exact ⟨op_solo_forward w two,op_solo_back w two⟩

#print axioms op_solo_forward
#print axioms op_solo_back
#print axioms op_solo_landau
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

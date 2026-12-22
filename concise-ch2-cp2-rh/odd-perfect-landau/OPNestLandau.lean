import OPNestUnit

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

/-- The threshold test, with arbitrarily many marked rows, is
    exactly the recovered prime norm question. -/
theorem op_nest_landau (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d) :
    (∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) ↔
    (∀ b H, rc_count Q e o b → rc_count Q e o H → (¬ SameRow Q H o) →
      ∃ S v, OPRowProduct Q e o S H v ∧ (∀ p, S p → ∃ q, OPNestRead Q e o d b p q) ∧
        OPNestAvoid Q e o d b S H) := by
  constructor
  · intro many b H hb hH nH
    obtain ⟨S,v,prod,read⟩ := op_nest_prime w two many hb hH
    have pick : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q :=
      fun p sp => ⟨e,read p sp⟩
    obtain ⟨p,sp⟩ := op_crowd_row prod nH
    exact ⟨S,v,prod,pick,(op_nest_unit w two prod pick).mpr ⟨p,sp,read p sp⟩⟩
  intro test b hb
  obtain ⟨S,v,prod,pick,avoid⟩ := test b e hb (count_one w) (am_one_live w)
  obtain ⟨p,_,hp,one,x,a,n,hx,bx,_,xp,xx,ae,pe⟩ := (op_nest_unit w two prod pick).mp avoid
  have nx : ¬ SameRow Q x o := fun xo =>
    read_no_back w bx ⟨b,hb,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
  exact ⟨x,a,n,hx,bx,xx,ae,(op_large w hx nx xx ae hp xp one pe).2.2.2.mpr am_refl⟩

#print axioms op_nest_landau
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

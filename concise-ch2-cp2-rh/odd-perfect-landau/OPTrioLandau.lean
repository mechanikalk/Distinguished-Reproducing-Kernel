import OPTrioMarks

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


/-- Prime norms supply families passing all shorter avoidance tests.
    This direction requires no construction of auxiliary roots. -/
theorem op_trio_forward (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d) :
    (∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) →
    (∀ b H, rc_count Q e o b → rc_count Q e o H → Within Q e o d H →
      ∃ S v, OPRowProduct Q e o S H v ∧ (∀ p, S p → ∃ q, OPNestRead Q e o d b p q) ∧
        (∀ i, Smaller Q e o i H → OPNestAvoid Q e o d b S i) ∧ ¬ OPTrioWindow Q e o d v S) := by
  have hd := rc_succ (count_one w) two
  intro many b H hb hH dh
  obtain ⟨S,v,prod,read⟩ := op_nest_prime w two many hb hH
  have pick : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q :=
    fun p sp => ⟨e,read p sp⟩
  have nH : ¬ SameRow Q H o := by
    intro ho
    obtain ⟨i,hi,di⟩ := dh
    exact roc_live w (count_one w) two (ro_proper w (roc_nonnegative w hd)
      (roc_nonnegative w hi) ((ag_rows w am_refl am_refl ho).mp di)).1
  obtain ⟨p,sp⟩ := op_crowd_row prod nH
  have unit : ∃ p, S p ∧ OPNestRead Q e o d b p e := ⟨p,sp,read p sp⟩
  have avoid := (op_nest_sharp w two prod pick).mpr (.inl unit)
  exact ⟨S,v,prod,pick,avoid,op_trio_miss w unit⟩

/-- A family with no triple yields a prime norm above the
    original bound. It suffices to apply the test at two rows. -/
theorem op_trio_back (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d) :
    (∀ b H, rc_count Q e o b → rc_count Q e o H → Within Q e o d H →
      ∃ S v, OPRowProduct Q e o S H v ∧ (∀ p, S p → ∃ q, OPNestRead Q e o d b p q) ∧
        (∀ i, Smaller Q e o i H → OPNestAvoid Q e o d b S i) ∧ ¬ OPTrioWindow Q e o d v S) →
    (∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) := by
  have hd := rc_succ (count_one w) two
  intro test b hb
  have dd : Within Q e o d d := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  obtain ⟨S,v,prod,pick,avoid,no⟩ := test b d hb hd dd
  obtain ⟨p,_,hp,one,x,a,n,hx,bx,_,xp,xx,ae,pe⟩ := (op_trio_marks w two prod dd pick avoid).1.mpr no
  have nx : ¬ SameRow Q x o := fun xo =>
    read_no_back w bx ⟨b,hb,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
  exact ⟨x,a,n,hx,bx,xx,ae,(op_large w hx nx xx ae hp xp one pe).2.2.2.mpr am_refl⟩

/-- The full prime norm question is equivalent to producing
    selected families where no three norms pass the common
    divisor test. The reverse direction uses just two marks. -/
theorem op_trio_landau (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d) :
    (∀ i, rc_count Q e o i → ∃ x a n, rc_count Q e o x ∧ Smaller Q e o i x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧ CountPrime Q e o n) ↔
    (∀ b H, rc_count Q e o b → rc_count Q e o H → Within Q e o d H →
      ∃ S v, OPRowProduct Q e o S H v ∧ (∀ p, S p → ∃ q, OPNestRead Q e o d b p q) ∧
        (∀ i, Smaller Q e o i H → OPNestAvoid Q e o d b S i) ∧ ¬ OPTrioWindow Q e o d v S) := by
  exact ⟨op_trio_forward w two,op_trio_back w two⟩

#print axioms op_trio_forward
#print axioms op_trio_back
#print axioms op_trio_landau
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

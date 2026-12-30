import AbcLiftHeight
import AbcLiftTally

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

variable {A B F H R V E : X}

/-- Construct the degree-independent coefficient at k. -/
def AbcLiftBound (Q : X → X → Prop) (e o k l N H : X) : Prop :=
  ∀ a b c n r t d x y z m s q R u g A B v V W U, AbcPoint Q e o a b c n r →
    AbcRaisedData Q e o a b c r t d x y z m s q R u g A B v V →
    Within Q e o l d → am_mul Q e o r d W → am_mul Q e o N W U →
    Within Q e o g U → AbcEstimate Q e o z s k H

theorem abc_lift_uniform (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e h) (four : am_mul Q e o h h F)
    (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e l)
    {N : X} (hN : rc_count Q e o N) (nN : ¬ SameRow Q N o) :
    ∃ j H I O, am_mul Q e o F l j ∧ rpow_at Q e o j l H ∧ rpow_at Q e o N l I ∧
      am_mul Q e o H I O ∧ rc_count Q e o O ∧ (¬ SameRow Q O o) ∧ AbcLiftBound Q e o k l N O := by
  have ph := abc_leg_two_prime w two
  have hl := rc_succ hk kl
  obtain ⟨J,hJ,fJ⟩ := cd_mul w (count_mul w ph.1 ph.1 four) hl
  have nJ := aq_live w fJ (aq_live w four ph.2.1 ph.2.1) (roc_live w hk kl)
  obtain ⟨U,JU,hU,nU,_⟩ := abc_power w hJ nJ hl
  obtain ⟨I,NI,hI,nI,_⟩ := abc_power w hN nN hl
  obtain ⟨O,hO,UI⟩ := cd_mul w hU hI
  refine ⟨J,U,I,O,fJ,JU,NI,UI,hO,aq_live w UI nU nI,?_⟩
  intro a b c n r t d x y z m s q R u g A B v V W Y point data ld rd NW gY X' T Z
  exact abc_lift_height w two four hk kl fJ JU hN nN NI UI point data ld rd NW gY

/-- E ≤ r is enough to pay for all the repetitions left over after
    comparing with the degree. No divisibility by r is required. -/
theorem abc_lift_pay (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hg : rc_count Q e o g) (ex : AbcLiftExcess Q e o g d E) (nE : ¬ SameRow Q E o)
    (Er : Within Q e o E r) (rd : am_mul Q e o r d v) :
    Within Q e o g v := by
  obtain ⟨x,_,dE⟩ := cd_mul w hd ex.1
  have gx := (ex.2 E x ex.1 dE).mpr (cd_self w ex.1)
  exact within_trans w (divisor_within w hg (aq_live w dE nd nE) gx)
    (abc_mul_mono w ex.1 hd Er (abc_within_self w d) (aq_comm w dE (cd_axis w ex.1)) rd)

/-- The same coefficient and the same degree test now apply on
    comparing E alone with N times r. -/
theorem abc_lift_allow (w : rw_marked Q e o f M D P)
    {N T : X} (hN : rc_count Q e o N) (bound : AbcLiftBound Q e o k l N H)
    (point : AbcPoint Q e o a b c n r) (ht : rc_count Q e o t) (td : IntrinsicSum Q t e d)
    (data : AbcRaisedData Q e o a b c r t d x y z m s q R u g A B v V)
    (ld : Within Q e o l d) (ex : AbcLiftExcess Q e o g d E)
    (Nr : am_mul Q e o N r T) (ET : Within Q e o E T) :
    AbcEstimate Q e o z s k H := by
  have keep := data
  obtain ⟨ad,_,_,_,nq,_,_,_,_,hg,ug,_⟩ := keep
  have hd := rpow_count ad
  have hr := (abc_positive w point).2.2.2.2.1
  obtain ⟨U,hU,rd⟩ := cd_mul w hr hd
  obtain ⟨Z,_,NU⟩ := cd_mul w hN hU
  obtain ⟨G,_,nG,uniq,_⟩ := abc_lift_excess w hg (fun go => nq ((am_zero w ug).mpr (.inr go))) hd
  have nE := fun Eo => nG (am_trans (uniq E ex) Eo)
  exact bound a b c n r t d x y z m s q R u g A B v V U Z point data ld rd NU
    (abc_lift_pay w hd (roc_live w ht td) hg ex nE ET (am_compose w Nr rd NU))

#print axioms AbcLiftBound
#print axioms abc_lift_uniform
#print axioms abc_lift_pay
#print axioms abc_lift_allow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

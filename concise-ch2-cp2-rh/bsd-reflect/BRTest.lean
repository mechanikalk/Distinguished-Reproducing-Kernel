import BRLaw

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

variable {C : X → X → X → X → X → X → X → X → X → X → Prop}

/-- After forgetting the proposed slope, the measured test is
    equivalent to the simple order together with generation from
    some ordinate over the reflected abscissa. -/
theorem br_test (w : rw_marked Q e o f M D P)
    (hd : ZRational Q e o d) (nd : ¬ SameRow Q d o)
    (two : IntrinsicSum Q e e n) (dd : IntrinsicSum Q d d F)
    (law : BRLaw Q e o i p n q j d k V h F A J)
    (seq : HVSequence Q e o i p C) (rs : Aligned Q e s)
    (ra : Aligned Q e a) (na : ¬ SameRow Q a o)
    (rb : Aligned Q e b) (nb : ¬ SameRow Q b o) :
    (∃ r, BRRead Q e o n q j h C s a b r) ↔
      BSDOrderOne Q o C s ∧ ∃ Y, BHOne Q e o d Y k V := by
  have af := zr_axis w (zr_add w hd hd dd)
  have nf := aq_live w ((ri_double w two).mpr dd) (ri_two_live w two) nd
  have test := fun r Y (fr : am_mul Q e o F r Y) =>
    ((law.2.2 Y).2.2.1 r fr).2 C seq s a b rs ra na rb nb
  constructor
  · rintro ⟨r,read⟩
    obtain ⟨Y,fr,_⟩ := am_total w af r
    obtain ⟨order,gen⟩ := (test r Y fr).mp read
    exact ⟨order,Y,gen⟩
  rintro ⟨order,Y,gen⟩
  obtain ⟨r,fr⟩ := by_div w af nf Y
  exact ⟨r,(test r Y fr).mpr ⟨order,gen⟩⟩

/-- At the unit parameter the scale is one half. A square
    witness would put the unit in both classes one and two. -/
theorem br_half (w : rw_marked Q e o f M D P) (prime : CountPrime Q e o n)
    (hn : am_mul Q e o h n e) : ¬ BPSquare Q e o h := by
  have re := zr_whole w (.inl (count_one w))
  intro sq
  exact bz_odd w prime (count_one w) (fun div => bp_odd_one w prime (bhc_signed div))
    (am_one_live w) ⟨e,⟨e,re,am_one_left⟩,am_one_left⟩
    ⟨h,sq,aq_comm w hn (cd_axis w prime.1)⟩

#print axioms br_test
#print axioms br_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

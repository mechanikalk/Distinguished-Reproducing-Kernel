import OPPrimeNarrow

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

/-- A single positive shift through x suffices. Every positive
    count through x must divide the shift, and the whole norm
    must divide the shifted input. No list of primes is used. -/
theorem op_off_single (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p) :
    CountCover Q e o p ↔
      ∃ h y, rc_count Q e o h ∧ (¬ SameRow Q h o) ∧ IntrinsicSum Q x h y ∧ CountDvd Q e o p y ∧
        ∀ r, rc_count Q e o r → (¬ SameRow Q r o) → Within Q e o r x → CountDvd Q e o r h := by
  have ha := count_mul w hx hx xx
  have hp := rc_succ ha ae
  have np := roc_live w ha ae
  constructor
  · intro cover
    obtain ⟨y,_,⟨h,hh,nh,xh⟩,_,py,same⟩ := op_off_choice w hx hp np cover hx
    refine ⟨h,y,hh,nh,xh,py,?_⟩
    intro r hr nr rx
    have miss : ¬ CountDvd Q e o p r := fun pr =>
      read_no_back w ⟨e,count_one w,am_one_live w,ae⟩
        (within_trans w (divisor_within w hp nr pr) (within_trans w rx (count_square_bound w hx xx)))
    exact residue_gap_dvd w hr hh xh (same r hr nr rx miss)
  rintro ⟨h,y,_,_,xh,py,all⟩
  have unit : ∀ r, rc_count Q e o r → CountDvd Q e o r p → Within Q e o r x → SameRow Q r e := by
    intro r hr rp rx
    have nr : ¬ SameRow Q r o := by
      obtain ⟨_,_,prod⟩ := rp
      exact fun ro => np ((am_zero w prod).mpr (.inl ro))
    have hit := cd_diff w hr hx (all r hr nr rx) (cd_trans w rp py) (an_swap w xh)
    obtain ⟨k,hk,rk⟩ := cd_diff w hr (count_one w) (cd_trans w hit ⟨x,hx,xx⟩) rp ae
    exact (factor_one w hr hk rk).1
  have pe : ¬ SameRow Q p e := fun eq => aq_live w xx nx nx
    (rc_injective w ae ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  refine ⟨count_image_inside w hp,fun top => pe ((count_image_top w hp).mp top),?_⟩
  intro r hr sub
  obtain ⟨s,hs,rs⟩ := (count_image_order w hp).mpr sub
  rcases op_small w hx nx xx ae hr hs rs with rx|sx
  · exact .inr ((count_image_top w hr).mpr (unit r hr ⟨s,hs,rs⟩ rx))
  have se := unit s hs ⟨r,hr,aq_comm w rs (cd_axis w hs)⟩ sx
  have pr := am_congr w rs (am_one_right w (cd_axis w hr)) am_refl se
  exact .inl ((count_image_order w hr).mp (cd_move w (cd_self w hp) am_refl pr))

#print axioms op_off_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

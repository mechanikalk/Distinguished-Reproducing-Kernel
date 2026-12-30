import OPOrbitDrop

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


/-- If 4m < j+1, then 4m ≤ j. In the second length case
    this gives 2m ≤ u, so 2mx ≤ ux ≤ k+1 ≤ 2k. -/
theorem op_orbit_thin {L D' F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (ke : IntrinsicSum Q k e L) (hx : rc_count Q e o x)
    (hj : rc_count Q e o j) (je : IntrinsicSum Q j e h)
    (hm : rc_count Q e o m) (mm : IntrinsicSum Q m m D')
    (dd : IntrinsicSum Q D' D' F) (high : Smaller Q e o F h)
    (mx : am_mul Q e o m x y)
    (length : SameRow Q x e ∧ Within Q e o j k ∨
      (¬ SameRow Q x e) ∧ ∃ u v U', rc_count Q e o u ∧ am_mul Q e o u x v ∧
        IntrinsicSum Q u u U' ∧ Within Q e o j U' ∧ Within Q e o v L) :
    Within Q e o y k := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have hD := count_add w hm hm mm
  have fj := (op_bound w (count_add w hD hD dd) hj).resolve_right fun jf =>
    read_no_back w high (op_many_succ w jf je)
  rcases length with ⟨xe,jk⟩|⟨_,u,v,U',hu,ux,uu,ju,vl⟩
  · have ym := am_congr w mx (am_one_right w (cd_axis w hm)) am_refl xe
    exact within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ym⟩
      (within_trans w ⟨m,hm,mm⟩ (within_trans w ⟨D',hD,dd⟩ (within_trans w fj jk)))
  have du := op_limit_cancel w hd nd hD hu ((ri_double w two).mpr dd)
    ((ri_double w two).mpr uu) (within_trans w fj ju)
  obtain ⟨a,_,dx⟩ := cd_mul w hD hx
  obtain ⟨t,_,dk⟩ := cd_mul w hd hk
  have av := op_within_mul w hx du (aq_comm w dx (cd_axis w hx)) (aq_comm w ux (cd_axis w hx))
  have dy := op_reassociate w ((ri_double w two).mpr mm) mx dx
  obtain ⟨s,hs,se⟩ := (rc_cases hk).resolve_left nk
  have lt := (op_shift w ke ((ri_double w two).mp dk)).mpr ⟨s,hs,an_swap w se⟩
  exact op_limit_cancel w hd nd (count_mul w hm hx mx) hk dy dk
    (within_trans w av (within_trans w vl lt))

#print axioms op_orbit_thin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

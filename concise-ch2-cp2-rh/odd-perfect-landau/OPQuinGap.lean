import OPQuinClass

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

/-- For x = i+1 with i positive, c = ix+1 lies strictly between
    i² and x². The same row completes the factorization of x³+1. -/
theorem op_quin_gap (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (ex : IntrinsicSum Q i e x) (nx : ¬ SameRow Q i o)
    (xx : am_mul Q e o x x a) (xa : am_mul Q e o x a b)
    (xn : IntrinsicSum Q x e n) (be : IntrinsicSum Q b e v) :
    ∃ c, rc_count Q e o c ∧ (¬ SameRow Q c o) ∧ am_mul Q e o n c v ∧
      (∀ y, rc_count Q e o y → am_mul Q e o y y c → False) ∧
      (∃ z, am_mul Q e o i x z ∧ IntrinsicSum Q z e c) ∧
      ∀ g, IntrinsicSum Q a e g → IntrinsicSum Q c x g := by
  have law := (an_group w)
  have hx := rc_succ hi ex
  obtain ⟨z,hz,ix⟩ := cd_mul w hi hx
  obtain ⟨c,ze⟩ := law.reversible.toProbeSum.total z e
  have hc := rc_succ hz ze
  have zx := ad_right w law ex ix am_one_left xx
  have ci := bezout_translate w (an_swap w ex) ze zx
  refine ⟨c,hc,roc_live w hz ze,?_,?_,⟨z,ix,ze⟩,?_⟩
  · obtain ⟨r,_,xz⟩ := cd_mul w hx hz
    obtain ⟨s,_,xc⟩ := cd_mul w hx hc
    have rx := ag_distrib w ze xz (am_one_right w (cd_axis w hx)) xc
    have ra := ag_distrib w zx xz xx xa
    have sz := bezout_translate w (an_swap w zx) rx ra
    have sc := az_rotate w sz ze be
    obtain ⟨u,_,nc⟩ := cd_mul w (rc_succ hx xn) hc
    exact am_move w nc am_refl am_refl (law.single (ad_right w law xn xc am_one_left nc) sc)
  · intro y hy yy
    rcases op_bound w hy hi with yi|iy
    · have yx := within_trans w yi (show Within Q e o i x from ⟨e,count_one w,ex⟩)
      exact read_no_back w ⟨e,count_one w,am_one_live w,ze⟩ (op_mul_limits w hi hy yi yx yy ix)
    have xy := op_many_succ w iy ex
    exact read_no_back w ⟨i,hi,nx,ci⟩ (op_mul_limits w hy hx xy xy xx yy)
  intro g ae
  exact an_swap w (az_rotate w (an_swap w zx) ze ae)

#print axioms op_quin_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

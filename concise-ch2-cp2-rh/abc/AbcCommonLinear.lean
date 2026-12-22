import AbcCommonHeight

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

/-- Keep the same four readings even at every later endpoint.
    Here the base only has to beat a fixed linear comparison. -/
def AbcLinearHeight (Q : X → X → Prop) (e o k c : X) : Prop :=
  ∃ b s y, rc_count Q e o b ∧ (¬ SameRow Q b o) ∧ IntrinsicSum Q e b c ∧
    rc_count Q e o s ∧ (¬ SameRow Q s o) ∧ am_mul Q e o k s y ∧ Smaller Q e o y c ∧
    ∀ H t, Within Q e o c H → AbcWindow Q e o H t → AbcWindowHit Q e o t e b c s

/-- Even with saturation at every endpoint, each candidate column
    misses an entire image above any specified cutoff. -/
theorem abc_common_escape (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hh : rc_count Q e o h)
    (hu : rc_count Q e o u) (uv : Q u v) :
    ∃ c, rc_count Q e o c ∧ (¬ SameRow Q c o) ∧ AbcLinearHeight Q e o k c ∧
      Smaller Q e o h c ∧ ∀ C, AbcImage Q e o c C → ¬ ∃ x, C x ∧ Q x v := by
  have nu : ¬ SameRow Q u o := fun uo => (am_is_zero w).mpr uo v uv
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,uh⟩ := plus u h
  obtain ⟨j,ik⟩ := plus i k
  have hi := count_add w hu hh uh
  have hj := count_add w hi hk ik
  have nj := abc_add_live w hi hk (abc_add_live w hu hh nu uh) ik
  obtain ⟨b,c,s,z,hb,nb,sum,hs,ns,js,zc,all⟩ := abc_window_linear w hj
  have hc := count_add w (count_one w) hb sum
  have nc := abc_add_live w (count_one w) hb (am_one_live w) sum
  obtain ⟨y,hy,ks⟩ := cd_mul w hk hs
  have kj : Within Q e o k j := ⟨i,hi,an_swap w ik⟩
  have yz := abc_mul_mono w hk hs kj (abc_within_self w s) ks js
  have jz := divisor_within w hj (aq_live w js nj ns) ⟨s,hs,js⟩
  have iz := within_trans w (show Within Q e o i j from ⟨k,hk,ik⟩) jz
  have hz := within_trans w (show Within Q e o h i from ⟨u,hu,an_swap w uh⟩) iz
  have uz := within_trans w (show Within Q e o u i from ⟨h,hh,uh⟩) iz
  refine ⟨c,hc,nc,⟨b,s,y,hb,nb,sum,hs,ns,ks,abc_smooth_above w hy hc yz zc,all⟩,
    abc_smooth_above w hh hc hz zc,?_⟩
  rintro C ic ⟨x,cx,xv⟩
  have dvd := (abc_image_read w ic x).mp cx
  have hx := count_image_inside w hc dvd
  have xu := (ac_level w (cd_axis w hx) (cd_axis w hu) uv).mpr xv
  exact read_no_back w (abc_smooth_above w hu hc uz zc)
    (divisor_within w hc nu (cd_move w dvd am_refl xu))

theorem abc_common_linear (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k) :
    ¬ ∃ v, AbcCommonColumn Q e o (AbcLinearHeight Q e o k) v := by
  rintro ⟨v,col⟩
  obtain ⟨u,hu,uv⟩ := col.1
  obtain ⟨c,hc,nc,pick,_,miss⟩ := abc_common_escape w hk hu hu uv
  obtain ⟨C,ic⟩ := abc_image_exists w hc nc
  exact miss C ic (col.2 c hc nc pick C ic)

#print axioms AbcLinearHeight
#print axioms abc_common_escape
#print axioms abc_common_linear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

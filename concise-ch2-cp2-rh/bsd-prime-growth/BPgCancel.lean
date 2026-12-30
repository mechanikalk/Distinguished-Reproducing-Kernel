import BHqReturn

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- If x and y lie in the same box, the difference y − x can use at most
    twice the radius. Every further contribution to c passes from r to t. -/
theorem bpg_bound_shift (w : rw_marked Q e o f M D P)
    (bx : Box Q e o x u) (by' : Box Q e o y u)
    (uu : IntrinsicSum Q u u b) (zb : IntrinsicSum Q z b v)
    (vc : Within Q e o v c) (xc : IntrinsicSum Q x c d)
    (dr : IntrinsicSum Q d r s) (yt : IntrinsicSum Q y t s)
    (rz : IntrinsicSum Q r z p) : Within Q e o p t := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨g,xg⟩ := grp.reversible.onto x y
  have gb := bk_upper w (bq_box_diff w by' bx (an_swap w xg) uu)
  obtain ⟨a,gz⟩ := plus g z
  have av := bds_harmonic_add w gb (bo_inside w) gz (an_swap w zb)
  obtain ⟨h,hh,ah⟩ := within_trans w av vc
  obtain ⟨j,zh⟩ := plus z h
  have yj := defect_assoc w xg (az_rotate w gz zh ah) xc
  obtain ⟨q,rj⟩ := plus r j
  have yq := az_rotate w yj (an_swap w rj) dr
  exact ⟨h,hh,(ag_rows w am_refl am_refl (grp.cancel yq yt am_refl)).mp
    (defect_assoc w rz zh rj)⟩

/-- Past one common cutoff, the two signed totals use at most two copies
    of the endpoint square in the balance x + ia + r = y + t. -/
theorem bpg_cancel_bound (w : rw_marked Q e o f M D P)
    (thin : BOThin Q e o F) (next : BOThin Q e o G)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (hk : rc_count Q e o k) (ke : IntrinsicSum Q k e l) (le : IntrinsicSum Q l e m) :
    ∃ b, rc_count Q e o b ∧ ∀ n x y u v a c d r s t z,
      rc_count Q e o n → Within Q e o b n →
      BOTotal Q e o F n x → BOTotal Q e o G n y →
      am_mul Q e o n n u → am_mul Q e o m u v → Within Q e o v a →
      am_mul Q e o i a c → IntrinsicSum Q x c d → IntrinsicSum Q d r s →
      IntrinsicSum Q y t s → am_mul Q e o k u z →
      ∀ p, IntrinsicSum Q r z p → Within Q e o p t := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have he := count_one w
  obtain ⟨A,hA,left⟩ := thin e he (am_one_live w)
  obtain ⟨B,hB,right⟩ := next e he (am_one_live w)
  obtain ⟨j,AB⟩ := plus A B
  have hj := count_add w hA hB AB
  obtain ⟨b,jb⟩ := plus j e
  have hb := rc_succ hj jb
  refine ⟨b,hb,?_⟩
  intro n x y u v a c d r s t z hn bn Xn Yn nn mu va ia xc dr yt ku p rz
  have nz : ¬ SameRow Q n o := by
    obtain ⟨h,hh,bh⟩ := bn
    intro no
    exact roc_live w hj jb (ro_proper w (roc_nonnegative w hb) (roc_nonnegative w hh)
      ((ag_rows w am_refl am_refl no).mp bh)).1
  have jn := within_trans w (show Within Q e o j b from ⟨e,he,jb⟩) bn
  have bx := left n x x u hn nz (within_trans w ⟨B,hB,AB⟩ jn) Xn am_one_left nn
  have by' := right n y y u hn nz (within_trans w ⟨A,hA,an_swap w AB⟩ jn) Yn am_one_left nn
  have hu := count_mul w hn hn nn
  have hl := rc_succ hk ke
  obtain ⟨q,_,lu⟩ := cd_mul w hl hu
  obtain ⟨g,uu⟩ := plus u u
  have zg := az_rotate w (ad_right w grp ke ku am_one_left lu) uu
    (ad_right w grp le lu am_one_left mu)
  have hv := count_mul w (rc_succ hl le) hu mu
  have ha : rc_count Q e o a := by
    obtain ⟨h,hh,vh⟩ := va
    exact count_add w hv hh vh
  have ac := be_mono w ha (be_pos w hi ni) (am_one_right w (cd_axis w ha))
    (aq_comm w ia (cd_axis w ha))
  exact bpg_bound_shift w bx by' uu zg (within_trans w va ac) xc dr yt rz

#print axioms bpg_bound_shift
#print axioms bpg_cancel_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

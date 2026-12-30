import BEnTrack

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
variable {E₀ : X → Prop}

/-- Take the scale b to be three copies of k. The energy allowance
    uses two copies of z and the other term supplies the third.
    Cancel the same positive scale at the original endpoint. -/
theorem ben_cancel (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (kb1 : IntrinsicSum Q k k m) (kb2 : IntrinsicSum Q m k b)
    (bb : am_mul Q e o b b s)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o) (hn : rc_count Q e o n)
    (cv : am_mul Q e o n v c) (bv : am_mul Q e o b v a)
    (vv : am_mul Q e o v v r) (sg : am_mul Q e o s g u)
    (cv2 : am_mul Q e o c v z) (zz : IntrinsicSum Q z z y)
    (uy : Within Q e o u y) (ah : am_mul Q e o a h l)
    (rn : am_mul Q e o r n d) (du : IntrinsicSum Q d u j)
    (lj : Within Q e o l j) (hg : rc_count Q e o g) (hh : rc_count Q e o h) :
    (∀ x, am_mul Q e o k h x → Within Q e o x c) ∧
    (∀ x, am_mul Q e o k g x → Within Q e o x z) := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨t,two⟩ := plus e e
  have ht := rc_succ (count_one w) two
  have nt := ri_two_live w two
  have tk := (ri_double w two).mpr kb1
  have tz := (ri_double w two).mpr zz
  have hm := count_add w hk hk kb1
  have hb := count_add w hm hk kb2
  have hc := count_mul w hn hv cv
  have hz := count_mul w hc hv cv2
  constructor
  · intro x kh
    obtain ⟨q,te⟩ := plus t e
    have hq := rc_succ ht te
    obtain ⟨a',_,mul⟩ := cd_mul w hq hk
    have qk := am_move w mul am_refl am_refl (grp.single (ad_right w grp te tk am_one_left mul) kb2)
    have hx := count_mul w hk hh kh
    obtain ⟨i,hi,vx⟩ := cd_mul w hv hx
    obtain ⟨f',_,bh⟩ := cd_mul w hb hh
    have qx := bhc_assoc w qk kh bh
    have vb := aq_comm w bv (cd_axis w hv)
    have qi := packet_commute w vx qx (bhc_assoc w vb bh ah)
    have vc := aq_comm w cv2 (cd_axis w hv)
    have rz := am_compose w vv (aq_comm w cv (cd_axis w hv)) vc
    have dz := am_congr w rn rz am_refl am_refl
    obtain ⟨w₁,_,qz⟩ := cd_mul w hq hz
    have yz := ad_right w grp te tz am_one_left qz
    have jw := bds_harmonic_add w (bo_inside w) uy
      ((ag_rows w dz am_refl am_refl).mp du) (an_swap w yz)
    exact be_order w hv nv hx hc vx vc (be_order w hq (roc_live w ht te) hi hz qi qz
      (within_trans w lj jw))
  intro x kg
  have hx := count_mul w hk hg kg
  obtain ⟨i,_,mg⟩ := cd_mul w hm hg
  have tx := bhc_assoc w tk kg mg
  obtain ⟨q,hq,_,mq⟩ := bh_up w (show Smaller Q e o m b from ⟨k,hk,nk,kb2⟩)
    (count_square_bound w hb bb)
  have ms : Within Q e o m s := ⟨q,hq,mq⟩
  have iu := be_mono w hg ms (aq_comm w mg (cd_axis w hg)) (aq_comm w sg (cd_axis w hg))
  exact be_order w ht nt hx hz tx tz (within_trans w iu uy)

#print axioms ben_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

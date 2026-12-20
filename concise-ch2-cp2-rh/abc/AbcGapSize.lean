import AbcPack

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g i l m n r s t x y z : X}

/-- The comparison g ≤ b gives (ca)g ≤ abc ≤ xg. A positive
    gap lets us cancel g and retain the comparison ca ≤ x. -/
theorem abc_gap_side (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (hc : rc_count Q e o c)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (hx : rc_count Q e o x)
    (gb : Within Q e o g b) (ab : am_mul Q e o a b m) (mc : am_mul Q e o m c n)
    (ca : am_mul Q e o c a i) (xg : am_mul Q e o x g y) (ny : Within Q e o n y) :
    Within Q e o i x := by
  have hi := count_mul w hc ha ca
  obtain ⟨u,_,ig⟩ := cd_mul w hi hg
  have ib := am_compose w ca ab (aq_comm w mc (cd_axis w hc))
  have un := abc_mul_mono w hi hb (abc_within_self w i) gb ig ib
  have rg := cd_axis w hg
  exact (abc_order w hi hx).resolve_right (fun xi =>
    read_no_back w ((abc_dilate w hx hi hg ng (aq_comm w xg rg) (aq_comm w ig rg)).mp xi)
      (within_trans w un ny))

/-- Apply the comparison in both orders and add the two gaps.
    Since c = a+b, the two left sides add to c squared. -/
theorem abc_gap_size_at (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n l) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (ga : Within Q e o g a) (gb : Within Q e o g b)
    (xg : am_mul Q e o x g y) (div : CountDvd Q e o n y)
    (two : IntrinsicSum Q e e d) (cc : am_mul Q e o c c s) (dx : am_mul Q e o d x t) :
    Within Q e o s t := by
  obtain ⟨hc,_,hn,_⟩ := abc_positive w point
  obtain ⟨ha,hb,_,_,_,sum,⟨m,ab,mc⟩,_⟩ := point
  have ny := divisor_within w hn (aq_live w xg nx ng) div
  obtain ⟨i,_,ca⟩ := cd_mul w hc ha
  obtain ⟨j,_,cb⟩ := cd_mul w hc hb
  obtain ⟨u,hu,iu⟩ := abc_gap_side w ha hb hc hg ng hx gb ab mc ca xg ny
  obtain ⟨v,hv,jv⟩ := abc_gap_side w hb ha hc hg ng hx ga
    (aq_comm w ab (cd_axis w hb)) mc cb xg ny
  obtain ⟨l,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  have ij := ag_distrib w sum ca cb cc
  have xx := ad_right w (an_group w) two am_one_left am_one_left dx
  exact ⟨l,count_add w hu hv uv,raq_medial w iu jv ij uv xx⟩

theorem abc_gap_size_square (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n l) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (ga : Within Q e o g a) (gb : Within Q e o g b)
    (rr : am_mul Q e o r r x) (xg : am_mul Q e o x g y) (div : CountDvd Q e o n y)
    (two : IntrinsicSum Q e e d) (cc : am_mul Q e o c c s) (dx : am_mul Q e o d x t) :
    Within Q e o s t :=
  abc_gap_size_at w point (count_mul w hr hr rr) (aq_live w rr nr nr) hg ng ga gb xg div two cc dx

/-- If c exceeded twice the multiplier, then 2r² < rc ≤ c²,
    contradicting the simultaneous comparison. -/
theorem abc_gap_size (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n l) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (ga : Within Q e o g a) (gb : Within Q e o g b)
    (rr : am_mul Q e o r r x) (xg : am_mul Q e o x g y) (div : CountDvd Q e o n y)
    (two : IntrinsicSum Q e e d) (dr : am_mul Q e o d r z) : Within Q e o c z := by
  obtain ⟨hc,_⟩ := abc_positive w point
  have hd := rc_succ (count_one w) two
  obtain ⟨s,_,cc⟩ := cd_mul w hc hc
  obtain ⟨t,_,dx⟩ := cd_mul w hd (count_mul w hr hr rr)
  have st := abc_gap_size_square w point hr nr hg ng ga gb rr xg div two cc dx
  have hz := count_mul w hd hr dr
  apply (abc_order w hc hz).resolve_right
  intro zc
  obtain ⟨u,_,ru⟩ := cd_mul w hr hc
  have rz := aq_comm w (am_compose w dr rr dx) (cd_axis w hr)
  have tu := (abc_dilate w hz hc hr nr rz ru).mp zc
  obtain ⟨m,hm,_,zm⟩ := zc
  have low : Within Q e o r z := ⟨r,hr,ad_right w (an_group w) two am_one_left am_one_left dr⟩
  have rc := within_trans w low (show Within Q e o z c from ⟨m,hm,zm⟩)
  have us := abc_mul_mono w hr hc rc (abc_within_self w c) ru cc
  exact read_no_back w tu (within_trans w us st)

#print axioms abc_gap_side
#print axioms abc_gap_size_at
#print axioms abc_gap_size_square
#print axioms abc_gap_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

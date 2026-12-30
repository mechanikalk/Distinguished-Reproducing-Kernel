import BCnBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n s t x y z i j q l r : X}

/-- Three times the running sum of the triangles is (n+2) T(n).
    At the new endpoint b, the product increases by (b+1)b + T(b),
    which the triangle identity reads as three copies of T(b). -/
theorem bcn_volume_exact (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (vol : BCnC Q e o n x)
    (two : IntrinsicSum Q e e i) (three : IntrinsicSum Q i e j)
    (tri : BCnT Q e o n q) (nl : IntrinsicSum Q n i l) (jx : am_mul Q e o j x r) :
    am_mul Q e o l q r := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hi := rc_succ (count_one w) two
  have rj := cd_axis w (rc_succ hi three)
  have first := bo_sum_data w (ba_ones w)
  have data := bo_sum_data w first
  refine rc_induct hn (fun n => ∀ x q l r, BCnC Q e o n x → BCnT Q e o n q →
    IntrinsicSum Q n i l → am_mul Q e o j x r → am_mul Q e o l q r) ?_ ?_
    x q l r vol tri nl jx
  · intro n no x q l r vol tri nl jx
    have rl := cd_axis w (count_add w (rc_null no) hi nl)
    have ro := (am_zero w jx).mpr (.inr (bk_empty w no vol))
    exact am_move w (am_zero_right w rl) am_refl (am_rev (bk_empty w no tri)) (am_rev ro)
  intro a b ha ih ab x q l r vol tri bl jx
  have hb := rc_succ ha ab
  obtain ⟨u,old⟩ := bo_exists w data (rc_null am_refl) ha
  obtain ⟨t,prev⟩ := bo_exists w first (rc_null am_refl) ha
  obtain ⟨g,hit⟩ := first.1 b hb (roc_live w ha ab)
  have tb := (ag_rows w am_refl (ba_triangle_scan w hit) am_refl).mp
    (bk_next w first ha ab prev hit tri)
  have uq := bk_next w data ha ab old tri vol
  obtain ⟨m,bm⟩ := plus b e
  have hm := rc_succ hb bm
  have ml := defect_assoc w bm two bl
  obtain ⟨v,ju,_⟩ := am_total w rj u
  have mt := ih u t m v old prev (az_rotate w ab two bm) ju
  obtain ⟨h,_,bb⟩ := cd_mul w hb hb
  obtain ⟨d,_,mb⟩ := cd_mul w hm hb
  obtain ⟨k,qq⟩ := plus q q
  have kd := grp.single (ba_triangle_double w bb tri qq) (ad_right w grp bm bb am_one_left mb)
  obtain ⟨c,jq,_⟩ := am_total w rj q
  obtain ⟨p,mq,_⟩ := am_total w (cd_axis w hm) q
  obtain ⟨s,lq,_⟩ := am_total w (cd_axis w (rc_succ hm ml)) q
  have vd := ag_distrib w tb mt mb mq
  have dq := ad_right w grp three
    ((ri_double w two).mpr ((ag_rows w am_refl am_refl kd).mp qq)) am_one_left jq
  have pr := defect_assoc w vd dq (ag_distrib w uq ju jq jx)
  exact am_move w lq am_refl am_refl (grp.single (ad_right w grp ml mq am_one_left lq) pr)

theorem bcn_volume (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : am_mul Q e o n n s) (ns : am_mul Q e o n s t)
    (vol : BCnC Q e o n x) (two : IntrinsicSum Q e e i) (three : IntrinsicSum Q i e j)
    (xx : IntrinsicSum Q x x y) (jy : am_mul Q e o j y z) : Within Q e o t z := by
  have grp := an_group w
  have hi := rc_succ (count_one w) two
  have hs := count_mul w hn hn nn
  obtain ⟨l,nl⟩ := grp.reversible.toProbeSum.total n i
  have hl := count_add w hn hi nl
  obtain ⟨q,tri⟩ := bo_exists w (bo_sum_data w (ba_ones w)) (rc_null am_refl) hn
  obtain ⟨r,jx,_⟩ := am_total w (cd_axis w (rc_succ hi three)) x
  have lq := bcn_volume_exact w hn vol two three tri nl jx
  obtain ⟨d,qq⟩ := grp.reversible.toProbeSum.total q q
  obtain ⟨a,ld,_⟩ := am_total w (cd_axis w hl) d
  have az := grp.single (ag_distrib w qq lq lq ld) (ag_distrib w xx jx jx jy)
  obtain ⟨b,_,ls⟩ := cd_mul w hl hs
  exact within_trans w (be_mono w hs ⟨i,hi,nl⟩
    (aq_comm w ns (cd_axis w hs)) (aq_comm w ls (cd_axis w hs)))
    (be_mono w hl (ba_lower w hn nn tri qq) ls (am_move w ld am_refl am_refl az))

#print axioms bcn_volume_exact
#print axioms bcn_volume
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

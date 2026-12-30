import BGbBase
import BGbGap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z A B : X}

/-- Both readings have center −v t. Different count multipliers
    would bound the first scaled product by 6 v t and the center
    by 7 v t, though the scaled center has magnitude 8 v t. -/
theorem bgb_lock (w : rw_marked Q e o f M D P)
    (eight : BGbEight Q e m) (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (ha : rc_count Q e o a)
    (upper : ∃ r, IntrinsicSum Q v v r ∧ ∃ s, IntrinsicSum Q r v s ∧ Within Q e o a s)
    (hb : rc_count Q e o b) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hx : Whole Q e o x) (ax : am_mul Q e o a x A) (bx : am_mul Q e o b x B)
    (vt : am_mul Q e o v t z) (au : IntrinsicSum Q A z u) (bu : IntrinsicSum Q B z j)
    (mu : am_mul Q e o m u l) (mv : am_mul Q e o m j k)
    (er : Box Q e o l t) (es : Box Q e o k t) : SameRow Q a b := by
  refine (hs_row_cases w a b).resolve_right ?_
  intro different
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨hm,nm⟩ := bgb_size w eight
  obtain ⟨n,zn⟩ := grp.reversible.onto z o
  obtain ⟨q,tt⟩ := plus t t
  obtain ⟨y,my,_⟩ := am_total w (cd_axis w hm) x
  have small := bgb_gap w ha hb hm nm hx ax bx
    (an_swap w (ro_back w au zn)) (an_swap w (ro_back w bu zn))
    mu mv er es tt ht different y my
  obtain ⟨r,vv,s,rv,low⟩ := upper
  have hr := count_add w hv hv vv
  have hs := count_add w hr hv rv
  have hq := count_add w ht ht tt
  obtain ⟨d,_,sq⟩ := cd_mul w hs hq
  obtain ⟨g,mA,_⟩ := am_total w (cd_axis w hm) A
  have bound := bq_box_mul w (be_extent w low (be_self w ha)) small
    (packet_commute w my ax mA) sq
  have hz := count_mul w hv ht vt
  have tz := be_mono w ht (be_pos w hv nv) (am_one_right w (cd_axis w ht))
    (aq_comm w vt (cd_axis w ht))
  obtain ⟨p,_,mz⟩ := cd_mul w hm hz
  obtain ⟨h,zd⟩ := plus z d
  have ph := bk_upper w (bq_box_diff w (be_extent w tz er) bound
    (an_swap w (ag_distrib w au mA mz mu)) zd)
  obtain ⟨i,_,vq⟩ := cd_mul w hv hq
  obtain ⟨c,_,rq⟩ := cd_mul w hr hq
  have zz := ag_distrib w tt vt vt vq
  have ii := ad_right w grp vv vq vq rq
  have ci := ad_right w grp rv rq vq sq
  obtain ⟨_,_,two,four,more⟩ := eight
  have quadruple := am_compose w ((ri_double w two).mpr four)
    ((ri_double w two).mpr zz) ((ri_double w two).mpr ii)
  have cc := ad_right w grp more quadruple quadruple mz
  have total := az_rotate w ii (an_swap w ci) cc
  exact read_no_back w ⟨z,hz,aq_live w vt nv nt,zz⟩ (be_skip w total zd ph)

#print axioms bgb_lock
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

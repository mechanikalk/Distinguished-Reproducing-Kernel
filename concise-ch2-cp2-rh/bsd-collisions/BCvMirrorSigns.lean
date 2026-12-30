import BCvMirror

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g i j k l m n p q r s t u v x y z : X}

/-- The two equal pair counts differ from the first count by the
    same amount. Cancel the common part before comparing the cost. -/
theorem bcv_mirror_upper (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e u) (uu : IntrinsicSum Q u u t)
    (pa : IntrinsicSum Q p a c) (cd : SameRow Q c d)
    (side : BCvMirrorHalf Q e o u v p c d j)
    (ta : am_mul Q e o t a z) (vj : am_mul Q e o v j y) : Within Q e o z y := by
  obtain ⟨h,l,up,sum,x,s,r,q,ul,uh,vr,sr,le⟩ := side
  obtain ⟨b,ua,_⟩ := am_total w (cd_axis w (rc_succ (count_one w) two)) a
  have hb := bp_grid w pa ((ag_rows w am_refl am_refl cd).mp pa) sum
    ((ri_double w two).mp up) ((ri_double w two).mp ua)
  have ub := (ri_double w two).mpr (ad_right w (an_group w) uu ua ua ta)
  have sy := (ag_rows w am_refl (am_congr w vr vj am_refl am_refl) am_refl).mp sr
  exact be_skip w (an_swap w (ag_distrib w hb uh ub ul)) (an_swap w sy) le

/-- When the paired scans agree at their common endpoint, completing
    the first count reverses the signed difference without changing d. -/
theorem bcv_mirror_signs (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (ha : Whole Q e o a)
    (two : IntrinsicSum Q e e u) (three : IntrinsicSum Q u e v)
    (ca : IntrinsicSum Q c a p) (cost : BCvMirror Q e o u v p p p c c d p)
    (uu : IntrinsicSum Q u u t) (ta : am_mul Q e o t a z)
    (vd : am_mul Q e o v d y) : Box Q e o z y := by
  obtain ⟨left,b,i,j,_,_,_,pb,ci,cj,vl,vr,vs,right⟩ := cost
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have hu := rc_succ (count_one w) two
  have ht := count_add w hu hu uu
  obtain ⟨h,_,vp⟩ := cd_mul w (rc_succ hu three) hp
  have ph := (ag_rows w am_refl am_refl (am_congr w vl vp am_refl am_refl)).mp pb
  have ch := (ag_rows w am_refl am_refl (am_congr w vr vp am_refl am_refl)).mp ci
  have ij := grp.cancel ci cj (am_congr w vr vs am_refl am_refl)
  obtain ⟨s,ab⟩ := grp.reversible.toProbeSum.total a b
  have si := grp.cancel (az_rotate w ca ab ph) ch am_refl
  have bi := (ag_rows w am_refl am_refl si).mp (an_swap w ab)
  obtain ⟨r,ar⟩ := grp.reversible.onto a o
  obtain ⟨x,tr,_⟩ := am_total w (cd_axis w ht) r
  have zx := ag_distrib w ar ta tr (am_zero_right w (cd_axis w ht))
  exact bds_box w (whole_mul w (.inl ht) ha ta) zx
    (bcv_mirror_upper w two uu bi ij right ta vd)
    (bcv_mirror_upper w two uu (defect_assoc w ca ar (zero c).2) am_refl left tr vd)

#print axioms bcv_mirror_upper
#print axioms bcv_mirror_signs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

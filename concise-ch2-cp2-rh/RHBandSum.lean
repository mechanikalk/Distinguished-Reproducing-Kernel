import RHBandGridSize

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

/-- On an enumeration of n consecutive indices starting with zero,
    count the k+1 contributions and check twice their sum against n(n+1). -/
def BandTriangle (Q : X → X → Prop) (e o n : X) (H : (X → X → Prop) → X → Prop) :=
  ∃ d c t, IntrinsicSum Q n e d ∧ rc_count Q e o c ∧
    H (fun k x => IntrinsicSum Q k e x) c ∧ IntrinsicSum Q c c t ∧ am_mul Q e o n d t

theorem band_triangle (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e n) :
    ∃ I H, BandSegment Q e o l n I H ∧ BandTriangle Q e o n H := by
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  refine band_segment_fold w pin hl le (BandTriangle Q e o) ?_ ?_
  · obtain ⟨d,ee⟩ := add e e
    have oe := (g.reversible.toProbeSum.zero g.origin e).1
    exact ⟨d,e,d,ee,count_one w,⟨o,e,rfl,oe,oe⟩,ee,am_one_left⟩
  rintro b m F hb bm ⟨d,c,t,bd,hc,prev,cc,bt⟩
  have hm := rc_succ hb bm
  have rm := am_star_axis w (rc_self w hm)
  have mb := aq_comm w (am_move w bt am_refl (g.single bd bm) am_refl) rm
  obtain ⟨u,mm,_⟩ := am_total w rm m
  obtain ⟨p,me⟩ := add m e
  obtain ⟨v,mp,_⟩ := am_total w rm p
  have tm := ag_distrib w bm mb (am_one_right w rm) mm
  have um := ag_distrib w me mm (am_one_right w rm) mp
  obtain ⟨h,mh⟩ := add m m
  obtain ⟨q,cm⟩ := add c m
  have qq := raq_medial w cc mh cm cm (az_rotate w tm mh um)
  exact ⟨p,q,v,me,count_add w hc hm cm,⟨c,m,prev,bm,cm⟩,qq,mp⟩

/-- One enumeration witnesses both the holomorphic triangular sum
    and the two scalar-grid sums for the same bound l. -/
def BandSumLaws (Q : X → X → Prop) (e o : X) :=
  ∀ l, rc_count Q e o l →
    ∃ n I H, IntrinsicSum Q l e n ∧ BandSegment Q e o l n I H ∧ BandTriangle Q e o n H ∧
      ∃ d t, am_mul Q e o n n d ∧ am_mul Q e o d n t ∧
        H (fun _ => H (fun _ x => x = e)) d ∧ H (fun r => H (BandDimension Q e o l r)) t

theorem band_sum_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    BandSumLaws Q e o := by
  intro l hl
  obtain ⟨n,le⟩ := (an_group w).reversible.toProbeSum.total l e
  obtain ⟨I,H,seg,tri⟩ := band_triangle w pin hl le
  have rn := am_star_axis w (rc_self w (rc_succ hl le))
  obtain ⟨d,nn,_⟩ := am_total w rn n
  obtain ⟨t,dn,_⟩ := am_total w (am_closed w nn rn) n
  have all : ∃ z, H (fun i => H (BandDimension Q e o l i)) z :=
    index_total w seg.1 (fun i hi => index_total w seg.1 (fun j hj => band_dimension_total w seg hi hj))
  obtain ⟨z,rows⟩ := all
  have eq := band_dimension_sum w pin seg le nn dn rows
  exact ⟨n,I,H,le,seg,tri,d,t,nn,dn,(band_counts w pin seg nn dn).1,eq ▸ rows⟩

#print axioms BandTriangle
#print axioms band_triangle
#print axioms BandSumLaws
#print axioms band_sum_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

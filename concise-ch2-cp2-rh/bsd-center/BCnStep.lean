import BCnTriangle
import BCnV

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Compare the increment in the second difference across a block of
    b=d+1 endpoints to twice the sum of the triangles in that block. -/
theorem bcn_step (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (db : IntrinsicSum Q d e b) (bc : IntrinsicSum Q b e c)
    (ha : rc_count Q e o a) (ab : IntrinsicSum Q a b n)
    (old : BCnC Q e o a x) (new : BCnC Q e o n y)
    (read : BCnV Q e o d c n v) (dc : am_mul Q e o d c u)
    (bu : am_mul Q e o b u l) (lv : am_mul Q e o l v r)
    (bn : am_mul Q e o b n i) (ci : am_mul Q e o c i j)
    (jj : IntrinsicSum Q j j k) (kk : IntrinsicSum Q k k h) :
    ∃ m s, IntrinsicSum Q x m y ∧ IntrinsicSum Q m m s ∧ BCnGap Q e o r s h := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hb := rc_succ hd db
  have hc := rc_succ hb bc
  have hn := count_add w ha hb ab
  obtain ⟨t,tri⟩ := bo_exists w (bo_sum_data w (ba_ones w)) (rc_null am_refl) hn
  obtain ⟨q,bt,_⟩ := am_total w (cd_axis w hb) t
  obtain ⟨m,xm,close⟩ := bcn_rectangle w ha hb ab ⟨e,count_one w,bc⟩ old new tri bt bn ci
  obtain ⟨s,mm⟩ := plus m m
  obtain ⟨p,qq⟩ := plus q q
  obtain ⟨T,tt⟩ := plus t t
  obtain ⟨z,hz,cn⟩ := cd_mul w hc hn
  obtain ⟨E,zz⟩ := plus z z
  obtain ⟨g,uv,_⟩ := am_total w (cd_axis w (count_mul w hd hc dc)) v
  have bz := packet_commute w cn bn ci
  have gap := bcn_v w hd nd db bc hn read tri dc uv tt cn zz
  have sc := bcn_gap_scale w gap (be_self w hb) (bhc_assoc w bu uv lv)
    (show am_mul Q e o b T p from by
      obtain ⟨f,bT,_⟩ := am_total w (cd_axis w hb) T
      exact am_move w bT am_refl am_refl (grp.single (ag_distrib w tt bt bt bT) qq))
    (show am_mul Q e o b E k from by
      obtain ⟨f,bE,_⟩ := am_total w (cd_axis w hb) E
      exact am_move w bE am_refl am_refl (grp.single (ag_distrib w zz bz bz bE) jj))
  exact ⟨m,s,xm,mm,bcn_gap_join w sc (bcn_gap_add w close close qq mm jj) kk⟩

#print axioms bcn_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

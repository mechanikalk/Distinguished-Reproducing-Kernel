import RHGaugeDrop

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F G H I J N T U V W Y Z : X × X}
variable {R S : (X × X) → (X × X) → Prop}

/-- Compare the two decompositions of R(0,u). The vertical change is
    k/j and the horizontal vector is simply transported with weight j.
    These are simultaneous consequences of the same uniqueness law. -/
theorem gauge_transfer (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (full : hs_defined Q e R)
    (lift : ChartLift Q e o R x y j) (step : GaugeStep Q e o R y j u v k)
    (xx : hs_pair Q e o sign e x e x d) (nd : ¬ SameRow Q d o)
    (lj : am_mul Q e o l j k)
    (src : hs_drop Q e o sign o u e x p a b c z)
    {a' b' c' z' : X}
    (dst : hs_drop Q e o sign o v e y q a' b' c' z') :
    IntrinsicSum Q l q p ∧ ∃ H, R (c,z) H ∧ hs_smul Q e o j (c',z') H := by
  obtain ⟨_,A,hit,base⟩ := lift
  obtain ⟨U,B,C,move,vert,tan,bc,bc'⟩ := gauge_components w step
  obtain ⟨G,H,h,one⟩ := gauge_push w law full hit move src
  obtain ⟨t,lq⟩ := (an_group w).reversible.toProbeSum.total l q
  obtain ⟨_,_,jh,two⟩ := gauge_pull (U:=U) w lj lq base vert tan bc bc' dst
  have aa := (law hit hit d).mp xx
  obtain ⟨tp,_,_,f1,f2⟩ := hs_drop_unique w (lift_image_axis w law (am_null w) move) aa nd two one
  exact ⟨(ag_rows w am_refl am_refl tp).mp lq,H,h,
    am_move w jh.1 am_refl am_refl f1,am_move w jh.2 am_refl am_refl f2⟩

theorem gauge_log (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (full : hs_defined Q e R)
    (lift : ChartLift Q e o R x y j) (step : GaugeStep Q e o R y j u v k)
    (xx : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d)
    (yy : hs_pair Q e o sign e y e y b) (pb : ro_positive Q e o b)
    (lj : am_mul Q e o l j k) :
    ∃ p q, PolarConnectionLog Q e o sign x u p ∧
      PolarConnectionLog Q e o sign y v q ∧ IntrinsicSum Q l q p := by
  obtain ⟨p,_,_,_,_,src⟩ := hs_drop_total w (am_null w) u xx pd.2
  obtain ⟨q,_,_,_,_,dst⟩ := hs_drop_total w (am_null w) v yy pb.2
  exact ⟨p,q,gauge_projection w xx pd src,gauge_projection w yy pb dst,
    (gauge_transfer w law full lift step xx pd.2 lj src dst).1⟩

/-- Take skew parts. This is a calculation on the actual normalized
    lifts, using the affine expression proved from their first jets. -/
theorem gauge_shift (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (law : hs_preserves Q e o sign R) (full : hs_defined Q e R)
    (lift : ChartLift Q e o R x y j) (step : GaugeStep Q e o R y j u v k)
    (xx : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d)
    (yy : hs_pair Q e o sign e y e y b) (pb : ro_positive Q e o b)
    (lj : am_mul Q e o l j k) (part : PolarConnectionPart Q e o l t)
    (xα : PolarConnection Q e o sign x u r) (yα : PolarConnection Q e o sign y v s) :
    IntrinsicSum Q t s r := by
  obtain ⟨p,q,xq,yq,lq⟩ := gauge_log w law full lift step xx pd yy pb lj
  obtain ⟨m,ts⟩ := (an_group w).reversible.toProbeSum.total t s
  have h := polar_connection_part_add w part ((polar_connection_log w pin yq).mp yα) lq ts
  have mr := polar_connection_part_unique w h ((polar_connection_log w pin xq).mp xα)
  exact (ag_rows w am_refl am_refl mr).mp ts

#print axioms gauge_transfer
#print axioms gauge_log
#print axioms gauge_shift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

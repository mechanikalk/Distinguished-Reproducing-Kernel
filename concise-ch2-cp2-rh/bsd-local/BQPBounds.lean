import BQPPartition

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d j k u v : X}

/-- Removing the final row still leaves every other label below
    the new bound. -/
theorem bqp_down (w : rw_marked Q e o f M D P)
    (bc : IntrinsicSum Q b e c) (uc : Smaller Q e o u c)
    (ne : ¬ SameRow Q u b) : Smaller Q e o u b := by
  obtain ⟨v,hv,nv,uv⟩ := uc
  obtain ⟨a,ha,av⟩ := (rc_cases hv).resolve_left nv
  obtain ⟨_,ua⟩ := (an_group w).reversible.toProbeSum.total u a
  have eq := rc_injective w (defect_assoc w ua av uv) bc am_refl
  have sum := (ag_rows w am_refl am_refl eq).mp ua
  exact ⟨a,ha,fun ao => ne ((rc_add_zero w ao).mp sum),sum⟩

/-- Add two bounds, keeping strictness if either gap is live. -/
theorem bqp_join (w : rw_marked Q e o f M D P)
    (jk : IntrinsicSum Q j k a) (uv : IntrinsicSum Q u v d)
    (ju : Within Q e o j u) (kv : Within Q e o k v) :
    Within Q e o a d ∧
    (Smaller Q e o j u ∨ Smaller Q e o k v → Smaller Q e o a d) := by
  obtain ⟨x,hx,jx⟩ := ju
  obtain ⟨y,hy,ky⟩ := kv
  obtain ⟨z,xy⟩ := (an_group w).reversible.toProbeSum.total x y
  have hz := count_add w hx hy xy
  have az := bp_grid w jx ky uv jk xy
  refine ⟨⟨z,hz,az⟩,fun strict => ⟨z,hz,?_,az⟩⟩
  intro zo
  obtain ⟨xo,yo⟩ := ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hy)
    ((ag_rows w am_refl am_refl zo).mp xy)
  rcases strict with left|right
  · exact read_no_back w left
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ((rc_add_zero w xo).mp jx))⟩
  exact read_no_back w right
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ((rc_add_zero w yo).mp ky))⟩

#print axioms bqp_down
#print axioms bqp_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

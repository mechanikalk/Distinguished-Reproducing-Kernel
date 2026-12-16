import SignedLiteralPoints
import SignedPathMirror

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- Recover the marked column from the table. The point test does
    not get to choose a different origin, unit or diagonal output. -/
theorem hs_point_full (r : ReturnsAt K e f o) (test : hs_point_return K) :
    cl_full K := by
  obtain ⟨b,i,y,j,blank,bb,ii,opposite,read⟩ := test
  have bo := r.spine.pin blank
  subst b
  have ie := datum_functional r.datum o o i e bb (r.1.1 o)
  subst i
  have yj := (hs_point_mirror r.spine (r.expand.label_axis ⟨e,e,ii⟩)).mp opposite
  apply hs_path_reduced r
  intro a x w ae ee
  have wy := datum_functional r.datum e e w y ee ii
  subst w
  obtain ⟨d,u,v,k,s,t,de,ed,reflected,xy,uv,xj,uk⟩ := read a x ae
  have vk := (hs_point_mirror r.spine (r.expand.label_axis ⟨e,d,ed⟩)).mp reflected
  exact nx_restore (nx_partner r) ⟨d,e,.inl ⟨de,ed⟩⟩
    ⟨s,xy,.inl uv⟩ (hs_path_negative r yj vk xj uk)

/-- The same reflected diagonal label works everywhere. Equality
    of the underlying rows allows the representative to be fixed
    before the new endpoint is chosen. -/
theorem hs_point_draw (r : ReturnsAt K e f o) (test : hs_path_return K) :
    hs_point_return K := by
  have p := r.spine
  obtain ⟨y,ee⟩ := Escape.table_value r e e
  obtain ⟨j,yj⟩ := (negate_bridge p).left y
  have mirror := (hs_point_mirror p (r.expand.label_axis ⟨e,e,ee⟩)).mpr yj
  refine ⟨o,e,y,j,p.origin,r.1.1 o,ee,mirror,?_⟩
  intro a x ae
  obtain ⟨d,u,v,de,ed,all⟩ := (hs_path_expand r).mp test a e e x y ae ee
  obtain ⟨k,vk⟩ := (negate_bridge p).left v
  have reflected := (hs_point_mirror p (r.expand.label_axis ⟨e,d,ed⟩)).mpr vk
  have neg := parallel_central r.source (negate_bridge p) (negate_parallel p)
  obtain ⟨s,xy,uv⟩ := hs_path_representatives (j := y) (k := v) r
    (all Eq (central_identity K)) (central_identity K) rfl rfl
  obtain ⟨t,xj,uk⟩ := hs_path_representatives r (all _ neg) neg yj vk
  exact ⟨d,u,v,k,s,t,de,ed,reflected,xy,uv,xj,uk⟩

/-- The two point readings suffice globally. No claim is made that
    two readings pin the order of each particular candidate pair. -/
theorem hs_point_paths (r : ReturnsAt K e f o) :
    hs_point_return K ↔ hs_path_return K :=
  ⟨fun t => (hs_path_full r).mpr (hs_point_full r t), hs_point_draw r⟩

theorem hs_point_datum :
    (WholeComparison K ∧ hs_point_return K) ↔ cl_datum K := by
  apply Iff.trans _ hs_path_datum
  constructor
  · rintro ⟨h,t⟩
    obtain ⟨_,_,_,r⟩ := comparison_one.mp h
    exact ⟨h,(hs_point_paths r).mp t⟩
  rintro ⟨h,t⟩
  obtain ⟨_,_,_,r⟩ := comparison_one.mp h
  exact ⟨h,(hs_point_paths r).mpr t⟩

#print axioms hs_point_full
#print axioms hs_point_draw
#print axioms hs_point_paths
#print axioms hs_point_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

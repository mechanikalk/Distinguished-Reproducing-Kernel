import SignedPathMotion
import NativeTriangleOpposite
import CentreRoots
import CentreCommute
import ClosureDatum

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
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- Under the central negation, the common compact label supplies
    a common reciprocal label. The zero case is included in FlipLabel. -/
theorem hs_path_negative (r : ReturnsAt K e f o)
    (yj : IntrinsicSum (Links K) y j o) (vk : IntrinsicSum (Links K) v k o)
    (xj : K x j z) (uk : K u k z) :
    nx_echo (Dual (Links K) e false) x y u v := by
  have p := r.spine
  have read := (Release.geometry r).2.2.2
  obtain ⟨t,xy,inv⟩ := (compact_label p yj x z).mp ((read x j z).mp xj)
  have uv := (opposite_label p vk u t).mpr ⟨z,(read u k z).mp uk,inv⟩
  exact ⟨t,xy,.inl uv⟩

/-- Only two central motions are used to convert the old readings to
    probe agreement. Their new edge must have the very same endpoints. -/
theorem hs_path_restore (r : ReturnsAt K e f o) (db : K d b u) (bd : K b d v)
    (test : ∀ M, CentralMotion K M →
      ∃ j k z, M y j ∧ M v k ∧ K x j z ∧ K u k z) :
    ∃ i j s t, K i j s ∧ K j i t ∧ SameProbes (Links K) x y s t := by
  obtain ⟨_,_,z,rfl,rfl,xy,uv⟩ := test Eq (central_identity K)
  have neg := parallel_central r.source (negate_bridge r.spine) (negate_parallel r.spine)
  obtain ⟨j,k,t,yj,vk,xj,uk⟩ := test _ neg
  exact nx_restore (nx_partner r) ⟨d,b,.inl ⟨db,bd⟩⟩
    ⟨z,xy,.inl uv⟩ (hs_path_negative r yj vk xj uk)

/-- The middle point can be held at the mark. It suffices to recover
    some reversal of each comparison with the diagonal label. -/
theorem hs_path_reduced (r : ReturnsAt K e f o)
    (test : ∀ a x y, K a e x → K e e y →
      ∃ i j s t, K i j s ∧ K j i t ∧ SameProbes (Links K) x y s t) :
    cl_full K := by
  rintro D dil ⟨a,b,c,d,x,y,ab,cd,hit⟩
  obtain ⟨w,s,t,we,ee,same⟩ := cl_reduce r r.spine.unit ab cd
  obtain ⟨p,q,j,k,pq,qp,back⟩ := test w s t we ee
  exact ⟨p,q,j,k,pq,qp,(back D dil).mp ((same D dil).mp hit)⟩

theorem hs_path_column (r : ReturnsAt K e f o)
    (test : ∀ a x y, K a e x → K e e y →
      ∃ d u v, K d e u ∧ K e d v ∧
        ∀ M, CentralMotion K M → ∃ j k z, M y j ∧ M v k ∧ K x j z ∧ K u k z) :
    cl_full K := by
  apply hs_path_reduced r
  intro a x y ae ee
  obtain ⟨i,u,v,ie,ei,labels⟩ := test a x y ae ee
  exact hs_path_restore r ie ei labels

/-- The literal test compares two-edge paths at every middle point.
    A blank middle point has a constant outgoing row. At a nonblank
    point the recovered comparison can avoid any finite set of rows. -/
theorem hs_path_full (r : ReturnsAt K e f o) :
    hs_path_return K ↔ cl_full K := by
  apply (hs_path_expand r).trans
  constructor
  · exact fun h => hs_path_column r (fun a => h a e e)
  intro full a b c x y ab bc
  rcases point_origin_split r.spine b with blank|live
  · have eq := r.spine.pin blank
    have ba : K b a y := by
      subst b
      have same := datum_functional r.datum o c y e bc (r.1.1 c)
      exact same.symm ▸ r.1.1 a
    have same : SameProbes (Links K) x y x y := fun _ _ => Iff.rfl
    exact ⟨a,x,y,ab,ba,hs_path_read r same⟩
  obtain ⟨d,u,v,db,bd,same,_⟩ := cl_close r full live ab bc (Release.single b)
  exact ⟨d,u,v,db,bd,hs_path_read r same⟩

/-- No marked point, second table or temperature parameter occurs
    in the new clause of the unmarked criterion. -/
theorem hs_path_datum :
    (WholeComparison K ∧ hs_path_return K) ↔ cl_datum K := by
  apply Iff.trans _ cl_exact.symm
  constructor
  · rintro ⟨whole,test⟩
    obtain ⟨_,_,_,r⟩ := comparison_one.mp whole
    exact ⟨whole,(hs_path_full r).mp test⟩
  rintro ⟨whole,full⟩
  obtain ⟨_,_,_,r⟩ := comparison_one.mp whole
  exact ⟨whole,(hs_path_full r).mpr full⟩

#print axioms hs_path_negative
#print axioms hs_path_restore
#print axioms hs_path_reduced
#print axioms hs_path_column
#print axioms hs_path_full
#print axioms hs_path_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

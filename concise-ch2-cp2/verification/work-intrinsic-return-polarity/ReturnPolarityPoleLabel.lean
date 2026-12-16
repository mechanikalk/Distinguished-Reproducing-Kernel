import ReturnPolarityBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}



variable {L : X → X → X → Prop}

/-- On the original names, exchanging signs reverses one column and
    takes the reciprocal of each nonzero reading. Zero is retained.
    Both directions hold even when points have repeated names. -/
theorem po_pole_label (g : gr_return Q e o M) (yb : po_neg Q o y b) (x z : X) :
    (Dual Q e false x y z ↔ ∃ a, Dual Q e true x b a ∧ FlipLabel Q e a z) ∧
    (Dual Q e true x b z ↔ ∃ a, Dual Q e false x y a ∧ FlipLabel Q e z a) := by
  obtain ⟨p,Y,R,G,E,F,O,d,sep,de,dz,st,_⟩ := ir_iff.mp (ex_reconstruct (gr_exact.mp g))
  have s : DistinctAxis R E := fun _ h => sep _ _ h
  have k := ir_carry_dual p s d de
  obtain ⟨u,dx⟩ := d.left x
  obtain ⟨v,dy⟩ := d.left y
  obtain ⟨l,db⟩ := d.left b
  obtain ⟨w,dw⟩ := d.left z
  have h := (ir_carry_sum d dy db dz).mp yb
  have a : Spine R E F O := (sx_table st).spine
  constructor
  · refine ((k false dx dy dw).trans (opposite_label a h u w)).trans (Iff.symm ?_)
    exact ir_carry_exists d fun dt => and_congr (k true dx db dt)
      (or_congr (and_congr (d.origin dt) (d.origin dw)) (ir_carry_inverse p s d de dt dw))
  refine ((k true dx db dw).trans (compact_label a h u w)).trans (Iff.symm ?_)
  exact ir_carry_exists d fun dt => and_congr (k false dx dy dt)
    (or_congr (and_congr (d.origin dw) (d.origin dt)) (ir_carry_inverse p s d de dw dt))

/-- The same pointwise exchange for any productive pair of tables. -/
theorem po_pole_exchange (g : gr_return Q e o M) (r : uf_reply Q e o K L)
    (yb : po_neg Q o y b) (x z : X) :
    (L x y z ↔ ∃ a, K x b a ∧ FlipLabel Q e a z) ∧
    (K x b z ↔ ∃ a, L x y a ∧ FlipLabel Q e z a) := by
  obtain ⟨k,l⟩ := (uf_test g).mp r
  obtain ⟨a,c⟩ := po_pole_label g yb x z
  exact ⟨((l _ _ _).trans a).trans (exists_congr fun t => and_congr (k x b t).symm Iff.rfl),
    ((k _ _ _).trans c).trans (exists_congr fun t => and_congr (l x y t).symm Iff.rfl)⟩

#print axioms po_pole_label
#print axioms po_pole_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

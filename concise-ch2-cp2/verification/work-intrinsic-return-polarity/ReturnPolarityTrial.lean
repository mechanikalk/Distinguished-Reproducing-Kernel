import ReturnPolarityOrient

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

/-- A full evaluation of the sparse seed returns exactly its
    incidence and has one unprescribed reading at the silent point.
    Every inhabited finite stage has a larger storing stage. -/
def po_trial (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop) :=
  FullReply (kp_seed Q e o) L ∧ Equivalent Q (Links L) ∧
    (∃ u, ∀ z, ReadS L o o z ↔ z=u) ∧
    ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger L S T

/-- The single diagonal reading and the growth law force return at
    the same marks. No new calibration is made in this direction. -/
theorem po_trial_return (t : po_trial Q e o L) :
    Thin Q ∧ (∃ M, gr_return Q e o M) ∧ uf_reply Q e o L (sh_table L) := by
  obtain ⟨r,v,⟨u,m⟩,grow⟩ := t
  have d := kp_one_meter.mpr ⟨L,u,r,v,m⟩
  obtain ⟨answer,w,_,neg⟩ := kp_every_accepted d r
  have pos := kp_every d r
  obtain ⟨_,a,b,p,c,k⟩ := ptl_return.mpr ⟨w,(ptl_growth w).mpr grow⟩
  have row : ConstantRow L o e := fun y => answer.2.1 _ _ _ (.inr ⟨rfl,rfl⟩)
  have ea := (ir_mark p c).2.2.1 o e (fun y => (k _ _ _).mp (row y))
  obtain ⟨M,h⟩ := ex_marked.mpr ⟨p,c⟩
  have ob := ((ex_projections h).2.1 o).1.mp ((v.origin _).mp d.1.2.2.1)
  subst a b
  have g := po_move_return (gr_exact.mpr h) v.reverse
  exact ⟨d.1.2.1,⟨M,g⟩,(uf_test g).mpr ⟨pos,neg⟩⟩

theorem po_trial_iff : (∃ L, po_trial Q e o L) ↔ Thin Q ∧ ∃ M, gr_return Q e o M := by
  constructor
  · rintro ⟨_,t⟩
    have g := po_trial_return t
    exact ⟨g.1,g.2.1⟩
  rintro ⟨thin,M,h⟩
  obtain ⟨p,c⟩ := ex_reconstruct (gr_exact.mp h)
  have b := (dg_distinction.mp ⟨thin,p,c⟩).1
  obtain ⟨L,u,r,v,m⟩ := kp_one_meter.mp b
  have w := (kp_every_accepted b r).2.1
  exact ⟨L,r,v,⟨u,m⟩,(ptl_growth w).mp ((kp_cells w v).mp ⟨thin,e,o,p,c⟩)⟩

#print axioms po_trial
#print axioms po_trial_return
#print axioms po_trial_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

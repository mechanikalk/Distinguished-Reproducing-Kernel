import ReturnForcedCell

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

/-- Without a prescribed unit measurement, the exact class of
    inputs passing the one-cell experiment is the weaker chart. -/
theorem fj_weak : (∃ L, fj_cell Q e o L) ↔ dg_base Q e o := by
  constructor
  · rintro ⟨_,h⟩
    exact (fj_answers h).2.1
  intro d
  obtain ⟨f,st⟩ := dg_start.mp d
  obtain ⟨L,k,w,_⟩ := kp_accepted st
  exact ⟨L,fj_cell_back k w⟩

/-- The contact test is the entire remaining condition on a cell
    that has passed the finite origin test. -/
theorem fj_gap (h : fj_cell Q e o L) :
    (fj_datum Q ↔ cl_star L e) ∧ (cl_star L e ↔ po_keep Q e o L) ∧
    (po_keep Q e o L ↔ ∀ x, ∃ T, cl_larger L (fun z => z=e ∨ z=x) T) := by
  obtain ⟨k,d,w,_⟩ := fj_answers h
  obtain ⟨i,r⟩ := fj_witness k w
  have v := kp_seen k
  have clean : ∀ x, ¬ Q x x :=
    fun x u => Polar.clean r.spine (geometry r).2.1 x ((v x x).mp u)
  have corr : fj_datum Q ↔ ir_datum Q := by
    constructor
    · intro q
      obtain ⟨a,b,N,g⟩ := uf_return.mp ⟨fj_equiv.mp q,clean⟩
      exact ⟨a,b,ex_reconstruct (gr_exact.mp g)⟩
    rintro ⟨a,b,g,c⟩
    obtain ⟨N,t⟩ := ex_marked.mpr ⟨g,c⟩
    exact fj_equiv.mpr ⟨a,b,N,gr_base_of t⟩
  have cell : ir_datum Q ↔ ptl_cells L :=
    Iff.trans (show ir_datum Q ↔ Thin Q ∧ ir_datum Q from
      ⟨fun p => ⟨d.1.2.1,p⟩,And.right⟩) (kp_cells w v)
  exact ⟨corr.trans (cell.trans ((ptl_growth w).trans
      ((cl_finite_iff r).symm.trans (cl_star_iff r r.spine.unit).symm))),
    ⟨fun s => fj_star_iff.mpr ⟨h,s⟩,fun t => (fj_star_iff.mp t).2⟩,
    ⟨fun t => (fj_criterion.mp t).2.2,fun u => fj_two k u⟩⟩

/-- Exact incidence plus the finite observation determine a unique
    mark and both formulas, whether or not the stronger test holds. -/
theorem fj_independent (h : fj_cell Q e o L) (r : FullReply (kp_seed Q e o) K) :
    Agree L K ∧ Agree K (Dual Q e true) ∧ Agree (sh_table K) (Dual Q e false) ∧
    (∀ a, dg_uniform K a ↔ a=e) ∧ (∀ a, ∃ T, cl_larger K (fun z => z=a) T) ∧
    (cl_star L e ↔ cl_star K e) := by
  obtain ⟨_,d,_,_,l,_⟩ := fj_answers h
  obtain ⟨k,w,u,b⟩ := kp_every_accepted d r
  have t := kp_every d r
  obtain ⟨_,p⟩ := fj_witness k w
  exact ⟨fun x y z => (l x y z).trans (t x y z).symm,t,b,u,cl_single p,
    (fj_gap h).1.symm.trans (fj_gap (fj_cell_back k w)).1⟩

#print axioms fj_weak
#print axioms fj_gap
#print axioms fj_independent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

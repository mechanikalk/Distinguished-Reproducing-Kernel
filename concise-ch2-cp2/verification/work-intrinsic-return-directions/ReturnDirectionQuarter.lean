import ReturnDirectionKernels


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
variable {s n g : X}

/-- The same quarter-turn can act in both slots. Its square is
    the negative of the identity on rows. -/
theorem dr_quarter (r : ReturnsAt K e f o) (neg : Plus (Links K) e f e a o) :
    dr_pair K (dr_swap (Links K) e f a) (dr_swap (Links K) e f a) ∧
    dr_turn (Links K) (dr_swap (Links K) e f a) ∧
    (dr_invariant (Links K) (dr_swap (Links K) e f a) ↔
      ∃ i, Times (Links K) e f i i a) := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨fa,aa⟩ := antipode_data p neg
  have c := dr_swap_covers r fa.1 (Temperature.live_right p aa p.unit)
  refine ⟨⟨c,c,?_⟩,dr_exchange r fa.1,fun ⟨_,_,nx,xy,h⟩ => dr_swap_aligned_root r nx xy h,?_⟩
  · intro x y u v mx my z
    obtain ⟨_,xy,uv⟩ := dr_swap_form p ab fa aa mx my
    obtain ⟨_,yx,vu⟩ := dr_swap_form p ab fa aa my mx
    exact ⟨⟨fun t => Range.copy_entry r t xy uv,fun t => Range.copy_entry r t uv xy⟩,
      ⟨fun t => Range.copy_entry r t yx vu,fun t => Range.copy_entry r t vu yx⟩⟩
  intro h
  obtain ⟨_,_,nx,xy,dir⟩ := (dr_swap_iff r).mpr h
  exact ⟨_,_,nx,xy,_,dir,fun _ => Iff.rfl⟩

/-- A fixed direction of this particular motion detects the skew phase.
    The direction exists exactly when the unit identity probe closes. -/
theorem dr_quarter_cycle (r : ReturnsAt K e f o) (neg : Plus (Links K) e f e a o) :
    dr_invariant (Links K) (dr_swap (Links K) e f a) ↔ cl_identity K e := by
  apply (dr_quarter r neg).2.2.trans
  apply Iff.trans _ (cl_cycle r r.spine.unit).symm
  apply Iff.trans _ (ordered_cycle_iff r).symm
  constructor
  · rintro ⟨_,xx⟩
    obtain ⟨A,ph,_⟩ := nr_phase_code r (sy_skew r.spine (geometry r).2.2.1 neg xx)
    exact (ordered_phase_iff r).mpr ⟨A,ph⟩
  intro roots
  obtain ⟨i,j,ij⟩ := (Cycle.roots r).mpr roots
  obtain ⟨adj,unit,sum⟩ := (Cycle.output_iff r).mp ij
  have p := r.spine
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,sq⟩ := p.product adj.radial adj.radial
  have se := p.left_dist sum sq unit (p.times_zero_right adj.radial)
  exact ⟨i,op.cancel p.origin (op.commute p.origin se) neg ▸ sq⟩

#print axioms dr_quarter
#print axioms dr_quarter_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

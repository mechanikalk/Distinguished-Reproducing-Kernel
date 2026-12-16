import ModAnti

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open PencilMoves (product_axis zero_axis)
open Concise.FieldModel.PhaseGrowth (SymmetricReturn)
open Probes (Entries)
variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {B : X → X → X} {e f o x y z a b c d r s t u v m w k i j : X}

/-- The same two orientations occur as scalar motions of the table
    and as phases of either measurement graph. The nonscalar pair
    from adjoint_pair cannot supply these scalar actions. -/
theorem scalar_pair (closed : Flow.ClosedTable K) (whole : WholeComparison K) :
    let Q := Links K
    ∃ e f o i j, ReturnsAt K e f o ∧ Cycle.OrthogonalOutputs K i j ∧ i≠j ∧
      (∀ L, OrbitMeasure K L → ∀ x, TablePhase L x ↔ x=i ∨ x=j) ∧
      ∀ x, (x=i ∨ x=j) ↔
        (∀ a, ∃ b, ProjectiveScale Q e x a b) ∧
        (∀ a b c d t, ProjectiveScale Q e x a b → ProjectiveScale Q e x c d →
          (K a c t ↔ K b d t)) ∧
        ∀ a b c d u v, ProjectiveScale Q e x a b → ProjectiveScale Q e x c d →
          Projective.pairing Q e b c u → Projective.pairing Q e a d v → Plus Q e f u v o := by
  intro Q
  obtain ⟨e,f,o,i,j,law,_,orth,ne,_,graphs⟩ := selection K closed whole
  refine ⟨e,f,o,i,j,law,orth,ne,fun L g => (graphs L g).2.2.1,?_⟩
  intro x
  exact ((Cycle.orientations law orth).2 x).symm.trans
    ((Cycle.phase_iff law).trans (Cycle.phase_operator_iff law))

#print axioms scalar_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell

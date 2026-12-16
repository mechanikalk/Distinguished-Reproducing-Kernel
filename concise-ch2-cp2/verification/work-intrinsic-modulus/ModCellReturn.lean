import ModCellRead

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
namespace RootCell
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.FieldModel.PhaseGrowth (SymmetricReturn)
open Probes (Entries)

variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w k : X}

/-- On every returning table, symmetric comparison of iterated labels
    is equivalent to fixed square roots of all recovered norms. -/
theorem symmetric_iff (B : X → X → X) (law : ReturnsAt (Probes.Entries B) e f o) :
    SymmetricReturn B ↔ FixedRoots (Links (Probes.Entries B)) e f := by
  obtain ⟨p,anc,ab,ag⟩ := Release.geometry law
  have diag (x : X) : SquareValue (Links (Entries B)) e f (B x x) :=
    (Temperature.diagonal law (show Entries B x x (B x x) from rfl)).1
  constructor
  · rintro ⟨c,all⟩
    have unit := constant_unit B law (all o).1
    apply roots_of_shift p ab
    intro w a sw add
    have fa := norm_square_fixed p (square_sum p anc (unit_square p) sw add)
    have na := norm_sum_live p (unit_square p) sw p.unit add
    obtain ⟨x,_,adj,mul⟩ := sw
    have xx := line_pair p adj.radial adj mul
    have ca := Range.returned_form law (show Entries B x x (B x x) from rfl)
      (show Projective.form (Links (Entries B)) e true x x a from
        ⟨w,xx,(p.incidence.projective_plus p.moves _ _ _).mpr add⟩)
    obtain ⟨u,v,sym,eq⟩ := (all x).2
    rw [unit] at eq
    have ft := (symmetric_label B law u v).mp sym
    exact root_of_cube p ab fa na ca ft ((read_square B law (diag x) ft).mp eq)
  intro roots
  have unit (x : X) : B o x = e := law.1.1 x
  refine ⟨o,fun x => ⟨(unit x).trans (unit o).symm,?_⟩⟩
  obtain ⟨a,⟨w,xx,sum⟩,ca⟩ := (ag x x (B x x)).mp rfl
  have add := (p.incidence.projective_plus p.moves _ _ _).mp sum
  have sa := square_sum p anc (unit_square p) (diagonal_square p anc xx) add
  obtain ⟨_,fb,bb⟩ := roots a sa
  obtain ⟨u,sym,ft,tt⟩ := emit_root B law ca fb bb
  refine ⟨u,e,sym,?_⟩
  rw [unit]
  exact (read_square B law (diag x) ft).mpr tt

#print axioms symmetric_iff
end RootCell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

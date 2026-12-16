import ModCellShift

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

theorem symmetric_label (B : X → X → X) (law : ReturnsAt (Entries B) e f o) (x y : X) :
    B x y = B y x ↔ Adjoint (Links (Entries B)) e f (B x y) (B x y) := by
  have adj := RankTest.cell_adjoint B law x y
  exact ⟨fun eq => eq.symm ▸ adj,fun fixed => adjoint_unique law.spine fixed adj⟩

/-- Every constant row has the same value at its own index. -/
theorem constant_unit (B : X → X → X) (law : ReturnsAt (Entries B) e f o)
    (same : B c o = B c c) : B c c = e := by
  have adj := RankTest.cell_adjoint B law o c
  have unit : B o c = e := law.1.1 c
  rw [unit] at adj
  exact same.symm.trans (adjoint_unique law.spine adj (adjoint_unit law.spine))

/-- A comparison of iterated labels reads the square of a fixed label.
    Realizing d as a line pairing reduces the comparison to two diagonals. -/
theorem read_square (B : X → X → X) (law : ReturnsAt (Entries B) e f o)
    (sd : SquareValue (Links (Entries B)) e f d)
    (ft : Adjoint (Links (Entries B)) e f t t) :
    B t t = B d e ↔ Times (Links (Entries B)) e f t t d := by
  have p := law.spine
  have de := p.unit_pair (norm_square_fixed p sd).1
  have kd : Entries B d e (B d e) := rfl
  constructor
  · intro eq
    obtain ⟨r,_,rs,mul⟩ := sd
    have rr := line_pair p rs.radial rs mul
    have kr := Range.copy_entry law kd de rr
    obtain ⟨u,sq⟩ := p.product ft.1 ft.1
    have tt := line_pair p ft.1 ft sq
    have kt : Entries B t t (B d e) := eq
    have le := norm_refl p (Range.paired_output law kd)
    have ud := norm_antisymm p ((Range.diagonal_order law tt rr kt kr).mp le)
      ((Range.diagonal_order law rr tt kr kt).mp le)
    exact ud ▸ sq
  intro sq
  exact Range.copy_entry law kd de (line_pair p ft.1 ft sq)

/-- A fixed root b of the uncubed diagonal gives the actual symmetric
    cells at the unit column and the unit row with common value b³. -/
theorem emit_root (B : X → X → X) (law : ReturnsAt (Entries B) e f o)
    (ca : Cube (Links (Entries B)) e a d)
    (fb : Adjoint (Links (Entries B)) e f b b)
    (bb : Times (Links (Entries B)) e f b b a) :
    ∃ u, B u e = B e u ∧ Adjoint (Links (Entries B)) e f (B u e) (B u e) ∧
      Times (Links (Entries B)) e f (B u e) (B u e) d := by
  obtain ⟨p,_,ab,_⟩ := Release.geometry law
  obtain ⟨u,add⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) fb.1
  have ct := Range.returned_form law (show Entries B u e (B u e) from rfl) (p.unit_form add)
  have fixed := cube_fixed p ab fb ct
  exact ⟨u,(symmetric_label B law u e).mpr fixed,fixed,cube_product p ab bb ct ct ca⟩

#print axioms symmetric_label
#print axioms constant_unit
#print axioms read_square
#print axioms emit_root
end RootCell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

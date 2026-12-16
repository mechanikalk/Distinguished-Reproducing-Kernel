import ModCellBase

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

/-- The norm image on either measurement graph can be tested by
    squaring the fixed scalars recovered from that graph itself. -/
theorem measured_roots (law : ReturnsAt K e f o) (measure : OrbitMeasure K L) :
    FixedRoots (Links K) e f ↔
      ∀ n, DrawNorm L n ↔ ∃ b, DrawReal L b ∧ DrawRead L DrawMultiply b b n := by
  have d := links_tests law.datum
  have graph := (orbit_measure_at law.datum).mp measure
  have mul (b n : X) := ((matches_drawings d graph).mul b b n).trans
    ((measured_iff.mpr d).arithmetic.times b b n)
  have sq (n : X) := exists_congr (fun b => and_congr
    (norm_draw_real d graph b) (mul b n))
  constructor
  · intro roots n
    apply (norm_draw d graph n).trans
    apply Iff.trans _ (sq n).symm
    exact ⟨roots n,fun ⟨b,adj,bb⟩ => ⟨b,b,adj,bb⟩⟩
  exact fun all n hn => (sq n).mp ((all n).mp ((norm_draw d graph n).mpr hn))

theorem orientations (law : ReturnsAt K e f o) (test : Cycle.OrthogonalOutputs K i j)
    (measure : OrbitMeasure K L) :
    i≠j ∧ (∀ x, TablePhase L x ↔ x=i ∨ x=j) ∧
      DrawFormulas L i ∧ DrawFormulas L j := by
  have d := links_tests law.datum
  have g := (orbit_measure_at law.datum).mp measure
  obtain ⟨ne,only⟩ := Cycle.orientations law test
  have eq (x : X) := (table_phase_image d.1.geometry (sight_row_graph d g) x).trans
    ((Cycle.phase_iff law).symm.trans (only x))
  exact ⟨ne,eq,norm_formulas d g ((eq i).mpr (.inl rfl)),norm_formulas d g ((eq j).mpr (.inr rfl))⟩

theorem normalize (B : X → X → X) (law : ReturnsAt (Entries B) e f o)
    (roots : FixedRoots (Links (Entries B)) e f) (asym : ∃ x y, B x y ≠ B y x) :
    ∃ u v, Cycle.OrthogonalOutputs (Entries B) u v := by
  obtain ⟨_,w,plane⟩ := (RankTest.asymmetric_iff B law).mp asym
  obtain ⟨_,adj,_,_,mul⟩ := plane.1
  have sq := roots w ⟨_,_,adj,mul⟩
  exact (Cycle.roots law).mpr ((RankTest.centre_loop B law).mpr
    ((RankTest.square_iff B law plane).mpr sq))

theorem distinct_cells (law : ReturnsAt (Entries B) e f o)
    (test : Cycle.OrthogonalOutputs (Entries B) i j) : ∃ x y, B x y ≠ B y x := by
  obtain ⟨ne,_⟩ := Cycle.orientations law test
  obtain ⟨x,y,hi,hj⟩ := test.1
  change B x y=i at hi
  change B y x=j at hj
  exact ⟨x,y,fun eq => ne (hi.symm.trans (eq.trans hj))⟩

#print axioms measured_roots
#print axioms orientations
#print axioms normalize
#print axioms distinct_cells
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell

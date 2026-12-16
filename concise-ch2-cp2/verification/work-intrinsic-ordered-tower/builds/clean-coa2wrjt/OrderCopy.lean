import OrderAnchor

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open Probes (Entries)
open MotionTest RankTest SymmetryTest ReflectionTest OrbitTest ExtensionTest
namespace Mesh
variable {F : Type} [Fld F]

variable {X : Type} {e f o : X}

/- Coverage of the axis and isolation at the unit suffice together.
   There is no requirement here that every run should meet a point. -/
theorem copies (G : X → X → X) (r : ReturnsAt (Entries G) e f o)
    (g : GermInvariant (Entries G) e o)
    (reaches : ∀ x, Radial (Links (Entries G)) e x →
      ∃ U, PairedRun (Links (Entries G)) e f U ∧ Intersects (Links (Entries G)) e U x) :
    ∃ t, Copies G e o t := by
  have d := r.source.diagonal.tests
  have rows : PreservesRows G e o := by
    apply (SymmetryTest.axis_iff G r).mpr
    intro x y rx _ cell
    obtain ⟨U,run,hx⟩ := reaches x rx
    have tr := (MotionTest.trace_iff d).mpr ((axis_run d).mpr run)
    have nx : ¬ Origin (Links (Entries G)) x := fun zz => zz y ((zero_cell G r _ _).mp cell)
    exact ⟨U,x,(readout_iff G r).mpr tr,.inl rfl,OrbitTest.germ_sole G r g tr rx nx hx⟩
  obtain ⟨t,h⟩ := redo_partner G r
  exact ⟨t,(copy_iff G r).mpr ⟨rows,h⟩⟩

open ClaudeModel.Design

theorem copying_plane (fix : ∀ x : F, x†=x)
    (dec : ∀ x : F, Decidable (Square x)) (total : ∀ x : F, Square x ∨ Square (-x))
    (bound : ∀ x : F, ∃ n, Square (count F n + -x)) :
    letI := Cplx.field fix
    let G := compactPoint (F:=Cplx F)
    let K := Entries G
    let P := Links K
    LocalReturn G pe pf po ∧ WholeComparison K ∧ CentreRoots K ∧ GermInvariant K pe po ∧
    (∃ t, Copies G pe po t) ∧
    (∀ x, Radial P pe x → ∃ U, PairedRun P pe pf U ∧ Intersects P pe U x) ∧
    (∃ A : (Pt (Cplx F) → Cplx F) → Cplx F, Positive A ∧ AverageLaw G A ∧
      ∀ u v, A (fun z => kk u (up z) * kk (up z) v) = kk u v) ∧
    (∃ x y, G x y ≠ G y x) ∧ (∃ i w, PlaneAt P pe pf po i w) := by
  letI := Cplx.field fix
  intro G K P
  obtain ⟨r,eq⟩ := ReflectionExamples.model_frame (Cplx F)
  have g := (MotionTest.germ_iff r).mpr (single_unit fix bound eq)
  have reach := all_hits fix dec total bound P eq
  have roots := (model_centre (Cplx F)).mpr ⟨Cplx.i F,Cplx.i_sq fix,Cplx.i_conj fix⟩
  obtain ⟨p,law⟩ := positive_table (Cplx.i_sq fix) (Cplx.i_conj fix)
  exact ⟨(ReflectionTest.local_iff G).mpr r,datum_full r.datum,roots,g,copies G r g reach,
    reach,⟨_,p,law,reproduce (Cplx.i_sq fix) (Cplx.i_conj fix)⟩,forced_asymmetry p law⟩

#print axioms copies
#print axioms copying_plane
end Mesh
end Concise.FieldModel

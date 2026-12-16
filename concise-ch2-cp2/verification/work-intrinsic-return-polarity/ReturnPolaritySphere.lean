import ReturnPolarityCore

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


/-- Every single loop in the other polarity is in the unit orbit,
    including points on axes with repeated names. -/
theorem po_sphere (h : gr_return Q e o M) (x : X) :
    po_other Q x x ↔ ∃ D, Bridge Q Q D ∧ D e x := by
  have g := h.1
  have j := gr_exact.mp h
  have first := (po_at g e e).mpr ((po_calibrated g).mp h)
  constructor
  · intro hit
    obtain ⟨a,D,d,xa,al⟩ := g.2.2.2.1 x
    have l := ex_live_e g.1 g.2.1
    have ra := ge_aligned l (ex_projections j).2.2.2.1 g.2.2.1 al
    obtain ⟨t,at',ax⟩ := (po_at g a a).mp (((po_other_map d).edge xa xa).mp hit)
    obtain ⟨U,V,_,_,r⟩ := uf_rebase g ra at' ax
    obtain ⟨B,b,ea⟩ := gr_dilate_align j (gr_exact.mp r) (bridge_identity Q)
      (show e=e from rfl)
    exact ⟨_,bridge_chain b d.flip,a,ea,xa⟩
  rintro ⟨D,d,ex⟩
  exact ((po_other_map d).edge ex ex).mp first

/-- Literal use as a mark only requires unique names along its axis
    in addition to the single diagonal contact. -/
theorem po_unit (h : gr_return Q e o M) (x : X) :
    (∃ b N, gr_return Q x b N) ↔ DistinctAxis Q x ∧ po_other Q x x := by
  exact (exists_congr fun _ => exists_congr fun _ => gr_exact).trans
    ((gr_dilate_orbit (gr_exact.mp h) x).trans (and_congr Iff.rfl (po_sphere h x).symm))

/-- Diagonal contacts have a single orbit under the common group. -/
theorem po_transitive (h : gr_return Q e o M)
    (xx : po_other Q x x) (yy : po_other Q y y) :
    ∃ D, Bridge Q Q D ∧ Bridge (po_other Q) (po_other Q) D ∧ D x y := by
  obtain ⟨A,a,ex⟩ := (po_sphere h x).mp xx
  obtain ⟨B,b,ey⟩ := (po_sphere h y).mp yy
  have t := bridge_chain a.flip b
  exact ⟨_,t,po_other_map t,e,ex,ey⟩

#print axioms po_sphere
#print axioms po_unit
#print axioms po_transitive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

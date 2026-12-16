import ContactExist
import ContactReal
import ContactPrint

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

open NativeIncidenceDiagram (Relabel)

/- A unit-fixing incidence bijection need not fix a stream point.
   It does fix that point's printed first component. -/
theorem recur_image (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) (r : Relabel Q Q) (re : r.send e=e)
    (gi : Generator Q e i) (pr : Printed Q e i U)
    (again : Readings.Recurs Q e A U x) : Readings.Recurs Q e A U (r.send x) := by
  intro t pt n mn
  obtain ⟨k,u,a,mk,l,v,read,near⟩ := again t pt n mn
  have ball := rigid_ball h.spine r re pt near
  rw [printed_unit_fixed h ab g r re gi pr v read] at ball
  exact ⟨k,u,a,mk,l,v,read,ball⟩

theorem contact_fixed (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) (test : Readings.Recurrent Q e A)
    (r : Relabel Q Q) (re : r.send e=e) (ax : Readings.Reading A x x)
    (yx : Q y x) (c : Readings.Compatible Q e A y) : r.send x=x := by
  have adj := (reading_self_iff h g).mp ax
  have moved := (reading_self_iff h g).mpr (print_star h r re adj)
  obtain ⟨U,src,one⟩ := determines_contact h ab g test adj.1 yx c
  obtain ⟨i,gi,pr⟩ := src.1
  apply (one _).mp
  exact replace_real h ab g ax moved ((one _).mpr rfl) (recur_image h ab g r re gi pr)

/- The compatible end may vary with the polar pair. Fixing either
   self-reading fixes the other by the uniqueness of an axial neighbour. -/
theorem unit_pins (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) (test : Readings.Recurrent Q e A) (c : Readings.Contacts Q e A)
    (r : Relabel Q Q) (re : r.send e=e) : ∀ x, Readings.Reading A x x → r.send x=x := by
  intro x ax
  have p := h.spine
  have a := (reading_self_iff h g).mp ax
  rcases p.split a.1 with z|nz
  · exact print_origin p r z
  obtain ⟨y,b,edge,only⟩ := spine_real_polar p h.anchor a nz
  rcases c x y a.1 b.1 edge with cx|cy
  · have fy := contact_fixed h ab g test r re ((reading_self_iff h g).mpr b) edge cx
    exact only _ ((map_radial r re x).mp a.1) (fy ▸ (r.respects x y).mp edge)
  exact contact_fixed h ab g test r re ax (p.symmetric edge) cy

theorem contacts_still (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (motion : Readings.MovesFrame Q e f) (test : Readings.Recurrent Q e A) (c : Readings.Contacts Q e A) :
    Readings.StillReal Q f A := by
  have h := d.1.geometry
  obtain ⟨r,re,rf,move⟩ := motion
  exact ⟨r,rf,move,unit_pins h (dilation_order h.spine h.anchor d.2) g test c r re⟩

#print axioms recur_image
#print axioms contact_fixed
#print axioms unit_pins
#print axioms contacts_still
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

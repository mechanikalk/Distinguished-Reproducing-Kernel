import CommonShow
import CommonImages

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
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace Common
open EdgeTest
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

/- With the phase held fixed, a reported edge and its image have a
   common endpoint. An axial point can only stay put or move across it. -/
theorem along_contact (r : ReturnsAt K e f o) (h : Reporting K e o)
    (g : Corresponds D K K) (gi : Generator (Links K) e i) (di : D i i)
    (rx : Radial (Links K) e x) (xy : D x y) : x=y ∨ Links K x y := by
  have p := r.spine
  obtain ⟨d,de⟩ := (graph_iff r).mp g
  rcases p.split rx with z|live
  · exact .inl ((p.pin z).trans (p.pin ((d.origin xy).mp z)).symm)
  obtain ⟨U,⟨s,_⟩,⟨a,b,l,m,ab⟩,test⟩ := at_axis h ((p.aligned_axis x).mpr rx)
  obtain ⟨u,au⟩ := d.left a
  obtain ⟨v,bv⟩ := d.left b
  have uv := (d.edge au bv).mp ab
  have rv := push_radial p d de bv ((p.aligned_axis b).mp m.aligned)
  have pv := ((datum_axis_orbit r.datum).1 v ((p.aligned_axis v).mpr rv)).resolve_left
    (fun eq => p.origin u (eq ▸ links_swap uv))
  have second := test u v (fixed_endpoint r s g gi di l au) pv uv
  have no : x≠o := fun eq => live (eq.symm ▸ p.origin)
  have one {z : X} (xz : D x z) : z=y :=
    p.axis (push_radial p d de xy rx) (d.same_row xz xy)
  rcases test a b l m ab with ax|bx|eq
  · subst a
    obtain rfl := one au
    rcases second with eq|eq|eq
    · exact .inl eq.symm
    · exact .inr (eq ▸ links_swap uv)
    exact (no eq).elim
  · subst b
    obtain rfl := one bv
    rcases second with eq|eq|eq
    · exact .inr (eq ▸ uv)
    · exact .inl eq.symm
    exact (no eq).elim
  exact (no eq).elim

#print axioms along_contact

end Common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

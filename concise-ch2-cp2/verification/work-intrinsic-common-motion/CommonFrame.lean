import EdgeEntry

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


/- If a frame symmetry fixes a phase, its two recovered coordinates
   determine the row at every point. The mirror brings the remaining
   phase back to the first one, uniformly across the table. -/
theorem action_cases (r : ReturnsAt K e f o) (g : Corresponds D K K) (df : D f f)
    (gi : Generator (Links K) e i)
    (rigid : ∀ {M : X → X → Prop}, Corresponds M K K → M f f → M i i →
      ∀ {x y}, Radial (Links K) e x → M x y → x=y) :
    (∀ x y, D x y → SameRow (Links K) x y) ∨
    ∀ x y, D x y → Twin (Links K) e f x y := by
  have p := r.spine
  have rows {M : X → X → Prop} (m : Corresponds M K K) (mf : M f f) (mi : M i i) :
      ∀ x y, M x y → SameRow (Links K) x y := by
    intro x y dx
    obtain ⟨b,me⟩ := (graph_iff r).mp m
    obtain ⟨_,_,gx⟩ := p.cover x
    obtain ⟨_,_,gy⟩ := p.cover y
    obtain ⟨da,db⟩ := frame_coordinates p b me mf dx gx gy
    obtain rfl := rigid m mf mi gx.1 da
    obtain rfl := rigid m mf mi gx.2.1 db
    exact p.labels gx gy
  obtain ⟨j,di⟩ := g.1.1 i
  rcases phase_options r gi (graph_phase r g gi di) with eq|ij
  · exact .inl (rows g df (eq ▸ di))
  have tf : Twin (Links K) e f f f :=
    ⟨_,_,_,_,p.incidence.mark p.origin,p.incidence.mark p.origin,adjoint_zero p,adjoint_unit p⟩
  have mirror := (mirror_graph r).1
  have fixed := rows (g.chain mirror) ⟨f,df,tf⟩ ⟨j,di,adjoint_motion p (ij.reverse p)⟩
  right
  intro x y dx
  obtain ⟨z,yz⟩ := mirror.1.1 y
  have xz := fixed x z ⟨y,dx,yz⟩
  exact (ReflectionTest.twin_replace p yz (fun a => (xz a).symm)).reverse p

#print axioms action_cases

end Common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

import MotionOffset
import MotionPhase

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
variable {B : X → X → X} {k s : X}

namespace MotionTest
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


/- A run supplies a phase edge. Its endpoints and the two fixed
   marks let us avoid any three exceptional offsets constructively. -/
theorem fresh_two (p : Spine Q e f o) (rx : Radial Q e x) (ry : Radial Q e y)
    (ra : Radial Q e a) (rb : Radial Q e b) (rc : Radial Q e c)
    (ao : a≠o) (bo : b≠o) (co : c≠o)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ∃ t, Radial Q e t ∧ t≠x ∧ t≠y ∧ t≠o := by
  rcases axis_decision p ra rx with ax|ax
  · subst x
    rcases axis_decision p rb ry with by'|by'
    · exact ⟨c,rc,Ne.symm ac,fun eq => bc (by'.trans eq.symm),co⟩
    exact ⟨b,rb,Ne.symm ab,by',bo⟩
  rcases axis_decision p ra ry with ay|ay
  · subst y
    rcases axis_decision p rb rx with bx|bx
    · exact ⟨c,rc,fun eq => bc (bx.trans eq.symm),Ne.symm ac,co⟩
    exact ⟨b,rb,bx,Ne.symm ab,bo⟩
  exact ⟨a,ra,ax,ay,ao⟩

theorem phase_fresh (d : DualTests Q e f o) (run : AxisRun Q e U)
    (rx : Radial Q e x) (ry : Radial Q e y) (rz : Radial Q e z) :
    ∃ t, Radial Q e t ∧ t≠x ∧ t≠y ∧ t≠z := by
  have p := d.1.geometry.spine
  obtain ⟨i,gi,_⟩ := run.1
  obtain ⟨j,star,ij⟩ := (generator_edge d).mp gi
  have adj := (conjugate_iff p d.1.geometry.anchor).mp ((projective_star_iff p).mp star)
  have ji := p.symmetric ij
  have io : i≠o := fun h => p.origin j (h ▸ ij)
  have jo : j≠o := fun h => p.origin i (h ▸ ji)
  have ne : i≠j := fun h => Polar.clean p d.1.geometry.anchor j (h ▸ ij)
  have ie : i≠e := by
    intro h
    subst i
    exact ne (adjoint_unique p (adjoint_unit p) adj)
  have je : j≠e := by
    intro h
    subst j
    exact ne (adjoint_unique p (adj.reverse p) (adjoint_unit p))
  have re : Radial Q e e := .inl rfl
  have ro : Radial Q e o := zero_axis p.origin
  have choose {s t : X} (rs : Radial Q e s) (rt : Radial Q e t) :
      ∃ u, Radial Q e u ∧ u≠s ∧ u≠t ∧ u≠o :=
    fresh_two p rs rt adj.radial adj.1 re io jo (fun h => p.unit (h.symm ▸ p.origin)) ne ie je
  rcases axis_decision p ro rx with ox|ox
  · subst x
    obtain ⟨u,ru,uy,uz,uo⟩ := choose ry rz
    exact ⟨u,ru,uo,uy,uz⟩
  rcases axis_decision p ro ry with oy|oy
  · subst y
    obtain ⟨u,ru,ux,uz,uo⟩ := choose rx rz
    exact ⟨u,ru,ux,uo,uz⟩
  rcases axis_decision p ro rz with oz|oz
  · subst z
    exact choose rx ry
  exact ⟨o,ro,ox,oy,oz⟩

#print axioms fresh_two
#print axioms phase_fresh
end MotionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

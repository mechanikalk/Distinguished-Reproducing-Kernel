import BinaryNormal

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

namespace Binary
open EdgeTest hiding Reports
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

open Common (Restrict)

/- This step uses neither the speed of the observations nor a
   convergence principle. The observations used must single out
   their own endpoints, and may differ from point to point. -/
theorem fixes (p : Spine Q e f o) (ri : Radial Q e i)
    (read : ∀ x, Radial Q e x → x≠o → ∃ U z, Printed Q e i U ∧
      Intersects Q e U z ∧ (∀ w, Intersects Q e U w → w=z) ∧
      (z=x ∨ Q z x))
    (d : Bridge Q Q D) (de : D e e) (di : D i i) (x : X) (rx : Radial Q e x) :
    D x x := by
  rcases p.split rx with zero|nx
  · exact (p.pin zero).symm ▸ p.bridge_pin d
  obtain ⟨U,z,pr,hit,one,side⟩ := read x rx (fun eq => nx (eq.symm ▸ p.origin))
  obtain ⟨w,dw⟩ := d.left z
  have eq := one w (SymmetryTest.bridge_intersects p d de di ri pr dw hit)
  have dz : D z z := eq ▸ dw
  rcases side with rfl|zx
  · exact dz
  obtain ⟨y,dy⟩ := d.left x
  have h := ContactsTest.print_neighbour p rx (push_radial p d de dy rx)
    (p.symmetric zx) ((d.edge dy dz).mp (p.symmetric zx))
  exact h.symm ▸ dy

theorem density (plane : PlaneTests Q e f o) (ri : Radial Q e i)
    (d : Bridge Q Q D) (ei : D e i)
    (read : ∀ x, Radial Q e x → x≠o → ∃ U z, Printed Q e i U ∧
      Intersects Q e U z ∧ (∀ w, Intersects Q e U w → w=z) ∧
      (z=x ∨ Q z x)) : DualTests Q e f o := by
  have h := plane.geometry
  have normal := normal_image d ei (normal_axes h.spine h.anchor).1
  exact force_normal plane normal ri fun _ g de di => fixes h.spine ri read g de di

theorem commute (plane : PlaneTests Q e f o) (ri : Radial Q e i)
    (d : Bridge Q Q D) (ei : D e i)
    (read : ∀ x, Radial Q e x → x≠o → ∃ U z, Printed Q e i U ∧
      Intersects Q e U z ∧ (∀ w, Intersects Q e U w → w=z) ∧
      (z=x ∨ Q z x)) :
    Commute Q ∧ Abelian Q e f ∧ DilationTriple Q e := by
  have t := density plane ri d ei read
  have c := (dual_tests_start.mp t).2.1
  exact ⟨c,(commute_abelian plane.geometry.spine).mp c,t.2⟩

#print axioms fixes
#print axioms density
#print axioms commute

end Binary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

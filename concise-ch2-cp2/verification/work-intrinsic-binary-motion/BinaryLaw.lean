import BinaryContact
import BinaryFix
import BinaryAxis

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

/- All observations use the very same first image of the unit.
   The input is a predicate on a single binary incidence relation. -/
def Law (Q : X → X → Prop) (e f o : X) :=
  PlaneTests Q e f o ∧ ∃ D i y, Bridge Q Q D ∧
    (∀ {a b}, D a b → Radial Q a b) ∧ D e i ∧ D i y ∧ Q e y ∧
    (∀ U, Printed Q e i U → FastGraph Q e U →
      ∃ z, Intersects Q e U z ∧ ∀ w, Intersects Q e U w → w=z) ∧
    ∀ x, Radial Q e x → x≠o → ∃ U z, Printed Q e i U ∧ FastGraph Q e U ∧
      Intersects Q e U z ∧ (z=x ∨ Q z x)

theorem analyse (h : Law Q e f o) : DualTests Q e f o ∧ Complete Q e o := by
  obtain ⟨plane,D,i,y,d,ray,ei,iy,edge,all,read⟩ := h
  have t : DualTests Q e f o := by
    apply density plane (ray ei) d ei
    intro x rx nx
    obtain ⟨U,z,pr,fast,hit,side⟩ := read x rx nx
    obtain ⟨_,_,single⟩ := all U pr fast
    exact ⟨U,z,pr,hit,fun _ w => (single _ w).trans (single z hit).symm,side⟩
  have p := plane.geometry.spine
  have anc := plane.geometry.anchor
  have pi := (phase plane (i:=i)).mp ⟨D,y,d,ray,ei,iy,edge⟩
  have gi := phase_generator p anc ((phase_image_iff p anc).mp pi)
  refine ⟨t,?_,?_⟩
  · intro U sc
    exact (orient t gi).mp sc |>.elim (all U)
  intro x rx nx
  obtain ⟨U,z,pr,fast,hit,side⟩ := read x rx nx
  have sc := (orient t gi).mpr ⟨pr,fast⟩
  exact ⟨U,z,sc,hit,axis t sc hit,side⟩

theorem write (t : DualTests Q e f o) (c : Complete Q e o) : Law Q e f o := by
  have p := t.1.geometry.spine
  have anc := t.1.geometry.anchor
  obtain ⟨_,_,⟨⟨i,j,s,edge,_⟩,_⟩,_⟩ :=
    c.2 e (.inl rfl) (fun eq => p.unit (eq.symm ▸ p.origin))
  have gi := (MotionTest.generator_edge t (x:=i)).mpr ⟨j,s,edge⟩
  have pi := (phase_image_iff p anc).mpr (generator_phase p anc (dilation_order p anc t.2) gi)
  obtain ⟨D,y,d,ray,ei,iy,k⟩ := (phase t.1).mpr pi
  refine ⟨t.1,D,i,y,d,ray,ei,iy,k,fun U pr fast => c.1 U ((orient t gi).mpr ⟨pr,fast⟩),?_⟩
  intro x rx nx
  obtain ⟨U,z,sc,hit,_,side⟩ := c.2 x rx nx
  obtain ⟨pr,fast⟩ := (orient t gi).mp sc
  exact ⟨U,z,pr,fast,hit,side⟩

theorem start : Law Q e f o ↔ Start Q e f o ∧ Complete Q e o :=
  ⟨fun h => ⟨dual_tests_start.mp (analyse h).1,(analyse h).2⟩,
    fun h => write (dual_tests_start.mpr h.1) h.2⟩

#print axioms Law
#print axioms analyse
#print axioms write
#print axioms start

end Binary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

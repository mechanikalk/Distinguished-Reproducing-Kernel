import ActionEntry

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

namespace Driven
open ActionFrame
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

/- Retain the printed values and their rate of approach. There is no
   requirement to choose paired witnesses through an entire run. -/
def Script (Q : X → X → Prop) (e : X) (U : X → X → Prop) :=
  (∃ i j, Projective.star Q e i j ∧ Q i j ∧ Flow.Printed Q e i U) ∧ Flow.FastGraph Q e U

theorem script_lift (d : DualTests Q e f o) (run : Script Q e U) :
    let p := d.1.geometry.spine
    let V := Pull U (Flag.point (Q:=Q) (e:=e) (f:=f))
    (∃ j, Generator (FlagPlane Q e f) (east p) j ∧ Printed (FlagPlane Q e f) (east p) j V) ∧
    FastGraph (FlagPlane Q e f) (east p) V ∧
    ∀ z : Flag Q e f, Intersects (FlagPlane Q e f) (east p) V z ↔ Intersects Q e U z.point := by
  intro p V
  obtain ⟨⟨i,k,s,b,pr⟩,sp⟩ := run
  have gi := (MotionTest.generator_edge d (x:=i)).mpr ⟨k,s,b⟩
  have a := d.1.geometry.anchor
  have lft := flag_lift p
  obtain ⟨j,rfl⟩ := lft.onto i
  obtain ⟨_,ai,_⟩ := generator_phase p a (dilation_order p a d.2) gi
  have ax := fun n x (_ : Mark Q e n) (v : U n x) => printed_radial p ai.radial pr v
  have uv : ∀ n x : Flag Q e f, V n x ↔ U n.point x.point := fun _ _ => Iff.rfl
  exact ⟨⟨j,(flag_generator_iff d (flag_tests d) j).mpr gi,
    lift_printed lft p (ae:=east p) (ai:=j) rfl ai.radial pr⟩,
    (lift_fast_iff lft p (ae:=east p) rfl uv).mpr sp,
    lift_intersects_iff lft p (ae:=east p) rfl uv ax⟩

theorem script_down (d : DualTests Q e f o) {V : Flag Q e f → Flag Q e f → Prop}
    {j : Flag Q e f} (gj : Generator (FlagPlane Q e f) (east d.1.geometry.spine) j)
    (pr : Printed (FlagPlane Q e f) (east d.1.geometry.spine) j V)
    (fast : FastGraph (FlagPlane Q e f) (east d.1.geometry.spine) V) :
    let p := d.1.geometry.spine
    ∃ U, Script Q e U ∧
      ∀ z : Flag Q e f, Intersects (FlagPlane Q e f) (east p) V z ↔ Intersects Q e U z.point := by
  intro p
  have gi := (flag_generator_iff d (flag_tests d) j).mp gj
  obtain ⟨k,s,b⟩ := (MotionTest.generator_edge d).mp gi
  have a := d.1.geometry.anchor
  have lft := flag_lift p
  obtain ⟨_,ai,_⟩ := generator_phase p a (dilation_order p a d.2) gi
  obtain ⟨U,pr',uv⟩ := descend_printed lft p (ae:=east p) (ai:=j) rfl ai.radial pr
  have ax := fun n x (_ : Mark Q e n) (v : U n x) => printed_radial p ai.radial pr' v
  exact ⟨U,⟨⟨_,k,s,b,pr'⟩,(lift_fast_iff lft p (ae:=east p) rfl uv).mp fast⟩,
    lift_intersects_iff lft p (ae:=east p) rfl uv ax⟩

theorem script_along (a : Equivalent Q D) (h : Script Q e U) : Script D e U := by
  obtain ⟨⟨i,j,s,b,pr⟩,fast⟩ := h
  exact ⟨⟨i,j,(a.star e i j).mp s,(a i j).mp b,(printed_transfer a e i U).mp pr⟩,
    (fast_transfer a e U).mp fast⟩

#print axioms Script
#print axioms script_lift
#print axioms script_down
#print axioms script_along

end Driven
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State


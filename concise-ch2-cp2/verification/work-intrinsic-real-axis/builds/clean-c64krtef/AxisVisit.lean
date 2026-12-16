import AxisTouch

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

namespace RealAxis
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

/- Orthogonal projection of a realized run through a fixed endpoint
   yields a unit-word program with contact at that endpoint. -/
theorem visit_touch (h : Basis.Basic Q e f i) (geom : FactorGeometry Q e f o)
    (ab : Abelian Q e f) (m : Mobile Q e f i) (self : Adjoint Q e f x x)
    (v : Continuity.Realized Q e x) :
    ∃ U, Printed Q e e U ∧ RealAxis.Compatible Q e U ∧ Touches Q e U x := by
  obtain ⟨V,⟨⟨j,gj,pr⟩,speed,live⟩,hit⟩ := v
  have g : RowGraph Q e f o (RowQuadrance Q e f o) := .inl fun _ _ _ => Iff.rfl
  have pv := printed_real geom ab g gj pr
  have fast := projected_fast geom ab g gj pr speed
  have good := speed_compatible h m pv fast
  have lim := (intersection_iff m speed live).mp hit
  have proj := project_end geom g m lim ((reading_self_iff geom g).mpr self)
  exact ⟨_,pv,good,cofinal_touches m good self.1 (end_cofinal h m pv proj)⟩

/- A constant zero program uses no phase symbol. -/
theorem touch_zero (h : Basis.Basic Q e f i) (m : Mobile Q e f i) (zero : Origin Q x) :
    ∃ U, Printed Q e e U ∧ RealAxis.Compatible Q e U ∧ Touches Q e U x := by
  have pr : Printed Q e e (Basis.Still Q e x) := by
    refine ⟨X,x,fun a => a,fun _ => .zero,?_⟩
    intro j y
    exact ⟨fun a => ⟨x,Basis.steady a.1 x,show Origin Q y from a.2.symm ▸ zero⟩,
      fun ⟨_,g,b⟩ => ⟨g.mark,h.panel.moves.zero_unique b zero⟩⟩
  have good := speed_compatible h m pr (h.turning.still_fast zero)
  refine ⟨_,pr,good,cofinal_touches m good (zero_axis zero) ?_⟩
  intro t _ n mn
  exact ⟨n,x,mn,now m mn,⟨mn,rfl⟩,.inl rfl⟩

#print axioms visit_touch
#print axioms touch_zero
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

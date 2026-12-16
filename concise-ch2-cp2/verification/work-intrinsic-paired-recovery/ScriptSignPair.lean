import ScriptSignConverse
import ScriptSignPolar

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign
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
open NativeIncidencePlane (Power)


open Positive ReversalAxis
variable {D M N U V : X → X → Prop}

/-- The joint condition on the original table is equivalent to
    the whole recovered scalar line being closed under square roots. -/
theorem script_sign_squares_iff (r : ReturnsAt K e f o) :
    positive_joint K ↔ ∀ x, Radial (Links K) e x → ∃ y, Times (Links K) e f y y x :=
  ⟨script_sign_all_squares r,script_sign_from_squares r⟩

/-- Agreement on the first leg determines the other on every row. -/
theorem script_sign_match (m : LinkedPair K M N) (n : LinkedPair K U V)
    (incl : ∀ x y, M x y → U x y) (ab : N a b) (ac : V a c) :
    SameRow (Links K) b c := by
  intro t
  obtain ⟨s,st⟩ := m.1.2.1 t
  exact (m.swap.link ab st).symm.trans (n.swap.link ac (incl _ _ st))

theorem script_sign_leg (m : LinkedPair K M N) (n : LinkedPair K U V)
    (incl : ∀ x y, M x y → U x y)
    (closed : ∀ {a b c}, V a b → SameRow (Links K) b c → V a c) :
    ∀ a b, V a b ↔ SaturateRows (Links K) N a b := by
  intro a b
  constructor
  · intro ab
    obtain ⟨c,ac⟩ := m.2.1.1 a
    exact ⟨_,ac,script_sign_match m n incl ac ab⟩
  rintro ⟨c,ac,same⟩
  obtain ⟨d,ad⟩ := n.2.1.1 a
  exact closed ad (fun t => (script_sign_match m n incl ac ad t).symm.trans (same t))

theorem script_sign_close_scale (s : ProjectiveScale Q e a x y) (h : SameRow Q y z) :
    ProjectiveScale Q e a x z := by
  obtain ⟨r,_,_,m,ea,xu,same⟩ := s
  exact ⟨r,_,_,m,ea,xu,fun t => (same t).trans (h t)⟩

#print axioms script_sign_squares_iff
#print axioms script_sign_match
#print axioms script_sign_leg
#print axioms script_sign_close_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptSign

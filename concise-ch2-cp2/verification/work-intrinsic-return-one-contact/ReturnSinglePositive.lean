import ReturnSingleLiteral

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
/-- A silent cell agrees with the origin diagonal and hence with its transpose. -/
theorem sgl_live (fr : sgl_frame Q e o M) (ne : ¬ ent_same Q x y y x) :
    ∃ H J, pmv_pair Q H J ∧ Chain H Q x y := by
  have b := (ent_marked.mp (sgl_exact.mp fr)).1
  rcases ent_detect b x y with p|off
  · exact p
  have zero := (ent_facts b).1
  have same : ent_same Q x y o o := by
    intro H J p
    exact ⟨fun h => (off H J p h).elim,fun h => (ent_void b zero H J p h).elim⟩
  exact (ne (ent_equiv.2.2 _ _ _ _ _ _ same
    (ent_equiv.2.1 _ _ _ _ (ent_flip b same)))).elim

theorem sgl_signal (fr : sgl_frame Q e o M) (ne : ¬ ent_same Q x y y x)
    (p : pmv_pair Q A B) (xu : A x u) (yv : A y v) :
    ∃ H J, pmv_pair Q H J ∧ Chain H Q u v := by
  have b := (ent_marked.mp (sgl_exact.mp fr)).1
  obtain ⟨P,T,r,i,xi,iy⟩ := sgl_live fr ne
  have m := (cpx_pairs b).1 A B p
  have flip := sc_swap b.1 m
  obtain ⟨j,ij⟩ := m.2.1.1 i
  exact ⟨_,_,pmv_join (pmv_of (rb_shift_back m)) (pmv_join r (pmv_of flip)),
    j,⟨x,xu,i,xi,ij⟩,(flip.2.2 ij yv).mp iy⟩

/-- One positive common probe, chosen separately for each paired motion. -/
def sgl_compare (Q : X → X → Prop) (x y : X) :=
  ∀ A B, pmv_pair Q A B → ∀ u v w z, A x u → A y v → B w x → B z y →
    ∃ H J, pmv_pair Q H J ∧ Chain H Q u v ∧ Chain H Q w z

#print axioms sgl_live
#print axioms sgl_signal
#print axioms sgl_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import ReturnLanguageArithmetic


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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

def ptl_minus (Q : X → X → Prop) (e x y z : X) := ptl_plus Q e y z x

def ptl_inverse (Q : X → X → Prop) (e x y : X) := ptl_times Q e x y e

def ptl_star (Q : X → X → Prop) (e x y : X) :=
  Radial Q e x ∧ Radial Q e y ∧ ∀ w, Radial Q e w →
    (Q w x ↔ ∃ c, ptl_times Q e w y c ∧ ∃ u, Origin Q u ∧ ptl_plus Q e e c u)

def ptl_positive (Q : X → X → Prop) (e x y z : X) :=
  ∃ a, ptl_pair Q e x y a ∧ ptl_plus Q e e a z

def ptl_negative (Q : X → X → Prop) (e x y z : X) :=
  ∃ a, ptl_pair Q e x y a ∧ ptl_minus Q e e a z

theorem ptl_sub (h : fc_basis Q e o) (x y z : X) :
    ptl_minus Q e x y z ↔ Projective.minus Q e x y z := ptl_add h y z x

theorem ptl_inv (h : fc_basis Q e o) (x y : X) :
    ptl_inverse Q e x y ↔ Projective.inverse Q e x y := ptl_mul h x y e

theorem ptl_conjugate (h : fc_basis Q e o) (x y : X) :
    ptl_star Q e x y ↔ Projective.star Q e x y := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun w => imp_congr Iff.rfl ?_))
  have link : (∃ c, ptl_times Q e w y c ∧ ∃ u, Origin Q u ∧ ptl_plus Q e e c u) ↔
      ∃ c, Projective.times Q e w y c ∧ Projective.opposite Q e e c :=
    exists_congr fun c => and_congr (ptl_mul h w y c)
      (exists_congr fun u => and_congr Iff.rfl (ptl_add h e c u))
  exact ⟨fun p => p.trans link,fun p => p.trans link.symm⟩

theorem ptl_pos (h : fc_basis Q e o) : Agree (ptl_positive Q e) (Projective.form Q e true) :=
  fun x y z => exists_congr fun a => and_congr (ptl_pairing h x y a) (ptl_add h e a z)

theorem ptl_neg (h : fc_basis Q e o) : Agree (ptl_negative Q e) (Projective.form Q e false) :=
  fun x y z => exists_congr fun a => and_congr (ptl_pairing h x y a) (ptl_sub h e a z)

#print axioms ptl_minus
#print axioms ptl_inverse
#print axioms ptl_star
#print axioms ptl_positive
#print axioms ptl_negative
#print axioms ptl_sub
#print axioms ptl_inv
#print axioms ptl_conjugate
#print axioms ptl_pos
#print axioms ptl_neg
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import ReturnArithmeticField
import ReturnArithmeticMeasure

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
theorem ah_metric (w : rw_marked Q e o f M D P) :
    (¬ SameRow Q x o ∧ ¬ SameRow Q y o) ↔ ∃ q t, aq_read Q e o x y q t ∧
      (∀ i j, aq_read Q e o x y i j → SameRow Q i q ∧ SameRow Q j t) ∧
      IntrinsicSum Q q t e ∧ am_star Q e o q q ∧ am_star Q e o t t ∧
      (SameRow Q t o ↔ ap_value Q e o x y o) ∧
      (SameRow Q q e ↔ ap_value Q e o x y o) := by
  obtain ⟨_,xx,_⟩ := ap_total w x x
  obtain ⟨_,yy,_⟩ := ap_total w y y
  exact (and_congr (not_congr (ah_anisotropic w xx).symm)
    (not_congr (ah_anisotropic w yy).symm)).trans (aq_domain w xx yy)

/-- The reading at every point is exactly the row of its two coordinates.
    On the scalar axis this same construction reads the input itself. -/
theorem ah_coordinates (w : rw_marked Q e o f M D P) (x : X) :
    ∃ a b, ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ∀ y, SameRow Q x y ↔ ap_value Q e o y e a ∧ ap_value Q e o y f b := by
  obtain ⟨a,b,u,ra,_,bf,s⟩ := av_coordinates w x
  obtain ⟨ea,fb⟩ := ap_coordinates w s bf ra
  refine ⟨a,b,ea,fb,?_⟩
  intro y
  constructor
  · exact fun r => ⟨ap_compat w ea r am_refl am_refl,ap_compat w fb r am_refl am_refl⟩
  rintro ⟨l,r⟩
  obtain ⟨c,d,v,rc,_,df,t⟩ := av_coordinates w y
  obtain ⟨ec,fd⟩ := ap_coordinates w t df rc
  exact (av_same w s bf ra t df rc).mpr ⟨ap_unique w l ec,ap_unique w r fd⟩

theorem ah_geometry (h : Concise.ContactInput.rows Q) :
    ∃ e o f M D P, rw_marked Q e o f M D P ∧
      (∀ x, ∃ a b, ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
        ∀ y, SameRow Q x y ↔ ap_value Q e o y e a ∧ ap_value Q e o y f b) ∧
      (∀ x y, ∃ a, ap_value Q e o x y a ∧ (Q x y ↔ Q a e) ∧
        ∀ b, ap_value Q e o x y b → SameRow Q b a) ∧
      (∀ x a, ap_value Q e o x x a → (SameRow Q a o ↔ SameRow Q x o)) ∧
      (∀ x y a b, ap_value Q e o x y a → ap_value Q e o y x b → am_star Q e o a b) ∧
      (∀ x y, (¬ SameRow Q x o ∧ ¬ SameRow Q y o) ↔
        ∃ q t, aq_read Q e o x y q t ∧
          (∀ i j, aq_read Q e o x y i j → SameRow Q i q ∧ SameRow Q j t) ∧
          IntrinsicSum Q q t e ∧ am_star Q e o q q ∧ am_star Q e o t t ∧
          (SameRow Q t o ↔ ap_value Q e o x y o) ∧
          (SameRow Q q e ↔ ap_value Q e o x y o)) ∧
      ∀ l m x y u v q t, am_mul Q e o l x u → am_mul Q e o m y v →
        ¬ SameRow Q l o → ¬ SameRow Q m o →
        (aq_read Q e o x y q t ↔ aq_read Q e o u v q t) := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  refine ⟨e,o,f,M,D,P,w,ah_coordinates w,?_,fun _ _ => ah_anisotropic w,
    fun _ _ _ _ => ah_symmetric w,fun _ _ => ah_metric w,
    fun _ _ _ _ _ _ _ _ => aq_rescaling w⟩
  intro x y
  obtain ⟨a,v,r⟩ := ap_total w x y
  exact ⟨a,v,ap_contact v,r⟩

#print axioms ah_metric
#print axioms ah_coordinates
#print axioms ah_geometry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

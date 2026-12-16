import ReturnPolarityHistory
import ReturnPolarityPoleSelect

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


variable {L : X → X → X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {A B : Y → Y → Y → Prop} {E : Y}

/-- The same correspondence can be compared before or after the
    compact incidence is recovered. Its sign may change. -/
theorem po_match (q : po_datum Q) (r : po_datum R) :
    Bridge (po_core Q) (po_core R) G ↔ Bridge Q R G ∨ Bridge Q (po_other R) G := by
  constructor
  · intro d
    have k := po_other_map d
    rcases po_sides q with ⟨u,_⟩|⟨_,u⟩ <;> rcases po_sides r with ⟨v,_⟩|⟨v,w⟩
    · exact .inl ⟨d.left,d.right,fun x y =>
        (u _ _).symm.trans ((d.edge x y).trans (v _ _))⟩
    · exact .inr ⟨d.left,d.right,fun x y =>
        (u _ _).symm.trans ((d.edge x y).trans (v _ _))⟩
    · exact .inr ⟨d.left,d.right,fun x y =>
        (u _ _).symm.trans ((k.edge x y).trans (po_other_eq v _ _))⟩
    exact .inl ⟨d.left,d.right,fun x y =>
      (u _ _).symm.trans ((k.edge x y).trans (w _ _))⟩
  rintro (d|d)
  · exact po_core_map d
  exact ⟨d.left,d.right,fun x y =>
    ((po_core_map d).edge x y).trans (po_unordered r _ _)⟩

/-- Exactly the remaining comparison problem for any two successful
    observations. Either complete table is sufficient. -/
theorem po_class (t : po_observe Q e K L) (s : po_observe R E A B) :
    let matchable := ∃ G, Bridge Q R G ∨ Bridge Q (po_other R) G
    (matchable ↔ ∃ H : X → Y → Prop, (∀ x, ∃ u, H x u) ∧ (∀ u, ∃ x, H x u) ∧
      ir_carry H K A) ∧
    (matchable ↔ ∃ H : X → Y → Prop, (∀ x, ∃ u, H x u) ∧ (∀ u, ∃ x, H x u) ∧
      ir_carry H L B) ∧
    (matchable ↔ ∃ H, (Bridge Q R H ∨ Bridge Q (po_other R) H) ∧ H e E ∧
      ir_carry H K A ∧ ir_carry H L B) := by
  obtain ⟨q,_,_,g,k⟩ := po_sound t
  obtain ⟨r,_,_,j,l⟩ := po_sound s
  have u := uf_select g k j l
  have b := (exists_congr fun G => po_match (G:=G) q r).symm
  refine ⟨b.trans u.1,b.trans (po_pole_select g k j l),?_⟩
  constructor
  · intro m
    obtain ⟨H,d,de,_,a,c,_⟩ := u.2.mp (b.mp m)
    exact ⟨H,(po_match q r).mp d,de,a,c⟩
  rintro ⟨H,h,_⟩
  exact ⟨H,h⟩

#print axioms po_match
#print axioms po_class
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

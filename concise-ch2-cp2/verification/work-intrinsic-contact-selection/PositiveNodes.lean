import PositiveFour
import PositiveSkew

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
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

/-- The four readings of one sample, with the same sample used
    on every pair. In particular the (e,e) output is a product. -/
theorem positive_node (r : ReturnsAt K e f o)
    (ze : K z e a) (zm : K z m b) (ez : K e z c)
    (ca : Times (Links K) e f c a d) :
    ∃ L, positive_mix K e f L ∧ L o o e ∧ L o e a ∧ L o m b ∧ L e e d := by
  have p := r.spine
  obtain ⟨_,_,mz,_⟩ := Polar.dual_value p (geometry r).2.1 (geometry r).2.2.1 true m z
  have rb := (Cycle.flip r zm (((geometry r).2.2.2 _ _ _).mpr mz)).radial
  refine ⟨_,fun _ leaf _ _ => leaf z,?_,?_,?_,?_⟩
  · exact ⟨_,_,r.1.1 z,positive_column r z,p.unit_left (.inl rfl)⟩
  · exact ⟨_,_,r.1.1 z,ze,p.unit_left (product_axes ca).2⟩
  · exact ⟨_,_,r.1.1 z,zm,p.unit_left rb⟩
  exact ⟨_,_,ez,ze,ca⟩

theorem positive_join {A B : X → X → X → Prop} {a' b' c' : X}
    (ha : positive_mix K e f A) (ao : A o o a) (ae : A o e b) (am : A o m b) (ad : A e e c)
    (hb : positive_mix K e f B) (bo : B o o a') (be : B o e b') (bm : B o m b') (bd : B e e c')
    (sa : Plus (Links K) e f a a' x) (sb : Plus (Links K) e f b b' y)
    (sc : Plus (Links K) e f c c' z) :
    ∃ L, positive_mix K e f L ∧ L o o x ∧ L o e y ∧ L o m y ∧ L e e z := by
  exact ⟨_,fun P leaf add scale => add A B (ha P leaf add scale) (hb P leaf add scale),
    ⟨_,_,ao,bo,sa⟩,⟨_,_,ae,be,sb⟩,⟨_,_,am,bm,sb⟩,⟨_,_,ad,bd,sc⟩⟩

theorem positive_pair_nodes {x' y' z' : X} (r : ReturnsAt K e f o)
    (ie : K i e a) (je : K j e b) (im : K i m b) (jm : K j m a)
    (ei : K e i c) (ej : K e j d)
    (ca : Times (Links K) e f c a x') (db : Times (Links K) e f d b y')
    (two : Plus (Links K) e f e e t) (ab : Plus (Links K) e f a b u)
    (sum : Plus (Links K) e f x' y' z') :
    ∃ L, positive_mix K e f L ∧ L o o t ∧ L o e u ∧ L o m u ∧ L e e z' := by
  obtain ⟨A,g,ao,ae,am,ad⟩ := positive_node r ie im ei ca
  obtain ⟨B,h,bo,be,bm,bd⟩ := positive_node r je jm ej db
  exact ⟨_,fun P leaf add scale => add A B (g P leaf add scale) (h P leaf add scale),
    ⟨_,_,ao,bo,two⟩,⟨_,_,ae,be,ab⟩,
    ⟨_,_,am,bm,(Seed.moves r.spine.incidence r.spine.moves).commute r.spine.origin ab⟩,⟨_,_,ad,bd,sum⟩⟩

#print axioms positive_node
#print axioms positive_join
#print axioms positive_pair_nodes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive

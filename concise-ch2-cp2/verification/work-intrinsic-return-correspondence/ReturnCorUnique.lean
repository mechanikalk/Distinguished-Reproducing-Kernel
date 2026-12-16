import ReturnCorMatch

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
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}


variable {W : X → Y → Prop} {z₁ z₂ u₁ v₁ w₁ x₁ y₁ r₁ : X}
variable {z₁' z₂' u₁' v₁' w₁' x₁' y₁' r₁' j'₁ : Y}
theorem cor_match_sign (h : cor_roots Q e f) (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (i : T a a') (sa : SquareValue Q e f a) :
    SquareValue R E F a' := by
  obtain ⟨_,p,r⟩ := cor_sqrt h s sa
  obtain ⟨_,j⟩ := m.2.1 _ (cb_root (m.1 i).1 p r)
  exact ⟨_,_,cb_real t (m.1 j).2,(m.2.2.2.2 j j i).mp r⟩

/-- Even a comparison specified only by the operation tables automatically
    extends every finite test used in the construction. -/
theorem cor_partial (h : cor_roots Q e f) (s : Start Q e f o)
    (k : cor_roots R E F) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) : cor_part Q e f o R E F O T := by
  obtain ⟨one,zero⟩ := ge_match_unit s t m
  have q := t.1.spine
  refine ⟨zero,one,fun i => ⟨cb_real s (m.1 i).1,cb_real t (m.1 i).2⟩,?_,?_,?_,
    fun i => ⟨cor_match_sign h s t m i,cor_match_sign k t s (cx_reverse m) i⟩⟩
  · intro _ _ _ _ _ _ i j l r
    obtain ⟨_,u⟩ := m.2.1 _ (cb_add (m.1 i).1 (m.1 j).1 l)
    exact q.incidence.single q.moves ((m.2.2.2.1 i j u).mp l) r ▸ u
  · intro _ _ _ _ i l r
    obtain ⟨_,u⟩ := m.2.1 _ (cb_neg (m.1 i).1 l)
    exact (Seed.moves q.incidence q.moves).cancel q.origin ((m.2.2.2.1 i u zero).mp l) r ▸ u
  intro _ _ _ _ _ _ i j l r
  obtain ⟨_,u⟩ := m.2.1 _ (cb_mul (m.1 i).1 (m.1 j).1 l)
  exact q.incidence.rays.single ((m.2.2.2.2 i j u).mp l) r ▸ u

theorem cor_unique (h : cor_roots Q e f) (s : Start Q e f o)
    (k : cor_roots R E F) (t : Start R E F O) :
    let W := cor_graph Q e f o R E F O
    ge_match Q e f o R E F O W ∧ W e E ∧ W o O ∧
    (∀ {x i j}, W x i → W x j → i=j) ∧ (∀ {x y i}, W x i → W y i → x=y) ∧
    (∀ {x y i j}, W x i → W y j →
      (Q x y ↔ R i j) ∧ (NormBelow Q e f x y ↔ NormBelow R E F i j)) ∧
    ∀ T, ge_match Q e f o R E F O T → ∀ x y, W x y ↔ T x y := by
  have m := cor_match h s k t
  obtain ⟨one,zero⟩ := ge_match_unit s t m
  have a := cor_partial h s k t m
  refine ⟨m,one,zero,fun i j => ge_match_single s t m i j,fun i j => ge_match_injective s t m i j,
    fun i j => ⟨ge_match_incidence s t m i j,cor_le s.1.spine t.1.spine a i j⟩,?_⟩
  intro T n x y
  have b := cor_partial h s k t n
  have back {z} (u : T x z) : cor_graph Q e f o R E F O x z := ⟨(n.1 u).1,_,b,u⟩
  refine ⟨?_,back⟩
  intro i
  obtain ⟨_,j⟩ := n.2.1 x (m.1 i).1
  exact ge_match_single s t m (back j) i ▸ j

#print axioms cor_match_sign
#print axioms cor_partial
#print axioms cor_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

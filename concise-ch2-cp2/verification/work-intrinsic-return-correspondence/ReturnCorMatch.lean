import ReturnCorImage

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
/-- A single partial pairing is enough to test a generated input. -/
def cor_graph (Q : X → X → Prop) (e f o : X) (R : Y → Y → Prop) (E F O : Y)
    (x : X) (y : Y) : Prop :=
  cb_constructible Q e f o x ∧ ∃ T, cor_part Q e f o R E F O T ∧ T x y

theorem cor_witness (s : Start Q e f o) (t : Start R E F O)
    (cx : cb_constructible Q e f o x) (i : cor_compatible Q e f o R E F O x x') :
    cor_graph Q e f o R E F O x x' := ⟨cx,_,cor_stable s t,i⟩

/-- Agreement requires neither coverage by the witness nor an assumption
    on the destination value. Both follow by extending that witness. -/
theorem cor_recognize (h : cor_roots Q e f) (s : Start Q e f o)
    (k : cor_roots R E F) (t : Start R E F O)
    (i : cor_graph Q e f o R E F O x x') :
    cor_compatible Q e f o R E F O x x' ∧ cb_constructible R E F O x' := by
  obtain ⟨cx,_,m,u⟩ := i
  obtain ⟨_,j,v⟩ := cor_image h s k t cx
  obtain ⟨_,n,l,y⟩ := j _ m
  have eq := cor_single s.1.spine t.1.spine n y (l u)
  exact ⟨eq ▸ j,eq ▸ v⟩

theorem cor_add_eq (p : Spine Q e f o) (q : Spine R E F O)
    (m : cor_part Q e f o R E F O T) (u : T a a') (v : T b b') (w : T c c')
    (l : Plus Q e f a b c) : Plus R E F a' b' c' := by
  obtain ⟨_,i⟩ := (Seed.moves q.incidence q.moves).sum_exists q.origin
    (m.2.2.1 u).2.1 (m.2.2.1 v).2.1
  exact cor_single p q m (m.2.2.2.1 u v l i) w ▸ i

theorem cor_mul_eq (p : Spine Q e f o) (q : Spine R E F O)
    (m : cor_part Q e f o R E F O T) (u : T a a') (v : T b b') (w : T c c')
    (l : Times Q e f a b c) : Times R E F a' b' c' := by
  obtain ⟨_,i⟩ := q.product (m.2.2.1 u).2.1 (m.2.2.1 v).2.1
  exact cor_single p q m (m.2.2.2.2.2.1 u v l i) w ▸ i

/-- Direct comparison of the two generated scalar lines. -/
theorem cor_match (h : cor_roots Q e f) (s : Start Q e f o)
    (k : cor_roots R E F) (t : Start R E F O) :
    ge_match Q e f o R E F O (cor_graph Q e f o R E F O) := by
  have m := cor_stable s t
  have p := s.1.spine
  have q := t.1.spine
  have read {x y} (i : cor_graph Q e f o R E F O x y) := (cor_recognize h s k t i).1
  refine ⟨fun i => ⟨i.1,(cor_recognize h s k t i).2⟩,?_,?_,?_,?_⟩
  · intro x cx
    obtain ⟨_,i,_⟩ := cor_image h s k t cx
    exact ⟨_,cor_witness s t cx i⟩
  · intro y cy
    obtain ⟨_,i,cx⟩ := cor_image k t h s cy
    exact ⟨_,cor_witness s t cx (cor_reverse i)⟩
  · intro _ _ _ _ _ _ u v w
    exact ⟨cor_add_eq p q m (read u) (read v) (read w),
      cor_add_eq q p (cor_flip m) (read u) (read v) (read w)⟩
  intro _ _ _ _ _ _ u v w
  exact ⟨cor_mul_eq p q m (read u) (read v) (read w),
    cor_mul_eq q p (cor_flip m) (read u) (read v) (read w)⟩

#print axioms cor_graph
#print axioms cor_witness
#print axioms cor_recognize
#print axioms cor_add_eq
#print axioms cor_mul_eq
#print axioms cor_match
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

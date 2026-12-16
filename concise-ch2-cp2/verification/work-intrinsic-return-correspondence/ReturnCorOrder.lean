import ReturnCorBase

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
theorem cor_flip (m : cor_part Q e f o R E F O T) :
    cor_part R E F O Q e f o (fun y x => T x y) :=
  ⟨m.1,m.2.1,fun i => (m.2.2.1 i).symm,
    fun i j u v => m.2.2.2.1 i j v u,fun i u v => m.2.2.2.2.1 i v u,
    fun i j u v => m.2.2.2.2.2.1 i j v u,fun i => (m.2.2.2.2.2.2 i).symm⟩

theorem cor_sum (p : Spine Q e f o) (q : Spine R E F O)
    (m : cor_part Q e f o R E F O T) (i : T a a') (j : T b b') :
    ∃ x y, T x y ∧ Plus Q e f a b x ∧ Plus R E F a' b' y := by
  obtain ⟨x,h⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (m.2.2.1 i).1.1 (m.2.2.1 j).1.1
  obtain ⟨y,k⟩ := (Seed.moves q.incidence q.moves).sum_exists q.origin
    (m.2.2.1 i).2.1 (m.2.2.1 j).2.1
  exact ⟨x,y,m.2.2.2.1 i j h k,h,k⟩

theorem cor_mul (p : Spine Q e f o) (q : Spine R E F O)
    (m : cor_part Q e f o R E F O T) (i : T a a') (j : T b b') :
    ∃ x y, T x y ∧ Times Q e f a b x ∧ Times R E F a' b' y := by
  obtain ⟨x,h⟩ := p.product (m.2.2.1 i).1.1 (m.2.2.1 j).1.1
  obtain ⟨y,k⟩ := q.product (m.2.2.1 i).2.1 (m.2.2.1 j).2.1
  exact ⟨x,y,m.2.2.2.2.2.1 i j h k,h,k⟩

theorem cor_gap (p : Spine Q e f o) (add : Plus Q e f x d y) :
    NormBelow Q e f x y ↔ SquareValue Q e f d := by
  refine ⟨?_,fun s => ⟨_,s,add⟩⟩
  rintro ⟨_,s,sum⟩
  exact ((Seed.moves p.incidence p.moves).cancel p.origin sum add) ▸ s

theorem cor_diff (p : Spine Q e f o) (q : Spine R E F O)
    (m : cor_part Q e f o R E F O T) (i : T a a') (j : T b b')
    (h : Plus Q e f a c b) (k : Plus R E F a' c' b') : T c c' := by
  obtain ⟨_,_,l⟩ := cx_mirror p (m.2.2.1 i).1
  obtain ⟨_,_,r⟩ := cx_mirror q (m.2.2.1 i).2
  have g := Seed.moves p.incidence p.moves
  have w := Seed.moves q.incidence q.moves
  have rc := ((p.incidence.projective_plus p.moves _ _ _).mpr h).2.1
  have rd := ((q.incidence.projective_plus q.moves _ _ _).mpr k).2.1
  exact m.2.2.2.1 (m.2.2.2.2.1 i l r) j
    (add_chain p (g.commute p.origin l) h (g.commute p.origin (g.plus_zero rc p.origin)))
    (add_chain q (w.commute q.origin r) k (w.commute q.origin (w.plus_zero rd q.origin)))

theorem cor_le (p : Spine Q e f o) (q : Spine R E F O)
    (m : cor_part Q e f o R E F O T) (i : T a a') (j : T b b') :
    NormBelow Q e f a b ↔ NormBelow R E F a' b' := by
  obtain ⟨_,h⟩ := (Seed.moves p.incidence p.moves).solve p.origin
    (m.2.2.1 i).1.1 (m.2.2.1 j).1.1
  obtain ⟨_,k⟩ := (Seed.moves q.incidence q.moves).solve q.origin
    (m.2.2.1 i).2.1 (m.2.2.1 j).2.1
  exact (cor_gap p h).trans ((m.2.2.2.2.2.2 (cor_diff p q m i j h k)).trans (cor_gap q k).symm)

theorem cor_single (p : Spine Q e f o) (q : Spine R E F O)
    (m : cor_part Q e f o R E F O T) (i : T a a') (j : T a b') : a' = b' :=
  have r := norm_refl p (m.2.2.1 i).1.1
  norm_antisymm q ((cor_le p q m i j).mp r) ((cor_le p q m j i).mp r)

#print axioms cor_flip
#print axioms cor_sum
#print axioms cor_mul
#print axioms cor_gap
#print axioms cor_diff
#print axioms cor_le
#print axioms cor_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

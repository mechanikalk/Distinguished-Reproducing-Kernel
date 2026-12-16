import ReturnCorWalk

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
/-- Signed displacements between paired marks. -/
def cor_disp (Q : X → X → Prop) (e f o : X) (R : Y → Y → Prop) (E F O : Y)
    (x : X) (y : Y) : Prop :=
  ∃ a b i j, cor_mark Q e f o R E F O a i ∧ cor_mark Q e f o R E F O b j ∧
    Plus Q e f b x a ∧ Plus R E F j y i

theorem cor_axes (s : Start Q e f o) (t : Start R E F O)
    (i : cor_mark Q e f o R E F O a a') : Radial Q e a ∧ Radial R E a' :=
  ⟨(norm_square_fixed s.1.spine (cor_mark_pos s t i).1).1,
   (norm_square_fixed t.1.spine (cor_mark_pos s t i).2).1⟩

theorem cor_disp_add (s : Start Q e f o) (t : Start R E F O)
    (i : cor_disp Q e f o R E F O x x') (j : cor_disp Q e f o R E F O y y')
    (l : Plus Q e f x y z) (r : Plus R E F x' y' z') :
    cor_disp Q e f o R E F O z z' := by
  obtain ⟨_,_,_,_,a,b,u,v⟩ := i
  obtain ⟨_,_,_,_,c,d,w,k⟩ := j
  have p := s.1.spine
  have q := t.1.spine
  have g := Seed.moves p.incidence p.moves
  have h := Seed.moves q.incidence q.moves
  obtain ⟨_,ac⟩ := g.sum_exists p.origin (cor_axes s t a).1 (cor_axes s t c).1
  obtain ⟨_,bd⟩ := g.sum_exists p.origin (cor_axes s t b).1 (cor_axes s t d).1
  obtain ⟨_,ac'⟩ := h.sum_exists q.origin (cor_axes s t a).2 (cor_axes s t c).2
  obtain ⟨_,bd'⟩ := h.sum_exists q.origin (cor_axes s t b).2 (cor_axes s t d).2
  exact ⟨_,_,_,_,cor_mark_add s t a c ac ac',cor_mark_add s t b d bd bd',
    p.plus_medial bd l u w ac,q.plus_medial bd' r v k ac'⟩

theorem cor_disp_neg (s : Start Q e f o) (t : Start R E F O)
    (i : cor_disp Q e f o R E F O x x')
    (l : Plus Q e f x y o) (r : Plus R E F x' y' O) :
    cor_disp Q e f o R E F O y y' := by
  obtain ⟨_,_,_,_,a,b,u,v⟩ := i
  have p := s.1.spine
  have q := t.1.spine
  have g := Seed.moves p.incidence p.moves
  have h := Seed.moves q.incidence q.moves
  have ob := g.commute p.origin (g.plus_zero (cor_axes s t b).1 p.origin)
  have ob' := h.commute q.origin (h.plus_zero (cor_axes s t b).2 q.origin)
  exact ⟨_,_,_,_,b,a,
    g.commute p.origin (add_chain p (g.commute p.origin l) (g.commute p.origin u) ob),
    h.commute q.origin (add_chain q (h.commute q.origin r) (h.commute q.origin v) ob')⟩

theorem cor_disp_scale (s : Start Q e f o) (t : Start R E F O)
    (i : cor_disp Q e f o R E F O x x') (j : cor_mark Q e f o R E F O y y')
    (l : Times Q e f x y z) (r : Times R E F x' y' z') :
    cor_disp Q e f o R E F O z z' := by
  obtain ⟨_,_,_,_,a,b,u,v⟩ := i
  have p := s.1.spine
  have q := t.1.spine
  obtain ⟨_,ac⟩ := p.product (cor_axes s t a).1 (cor_axes s t j).1
  obtain ⟨_,bc⟩ := p.product (cor_axes s t b).1 (cor_axes s t j).1
  obtain ⟨_,ac'⟩ := q.product (cor_axes s t a).2 (cor_axes s t j).2
  obtain ⟨_,bc'⟩ := q.product (cor_axes s t b).2 (cor_axes s t j).2
  exact ⟨_,_,_,_,cor_mark_product s t a j ac ac',cor_mark_product s t b j bc bc',
    p.right_dist u bc l ac,q.right_dist v bc' r ac'⟩

#print axioms cor_disp
#print axioms cor_axes
#print axioms cor_disp_add
#print axioms cor_disp_neg
#print axioms cor_disp_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

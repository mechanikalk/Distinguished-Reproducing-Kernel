import ReturnCorDisplacement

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
theorem cor_disp_times (s : Start Q e f o) (t : Start R E F O)
    (i : cor_disp Q e f o R E F O x x') (j : cor_disp Q e f o R E F O y y')
    (l : Times Q e f x y z) (r : Times R E F x' y' z') :
    cor_disp Q e f o R E F O z z' := by
  obtain ⟨_,_,_,_,c,d,u,v⟩ := j
  have p := s.1.spine
  have q := t.1.spine
  have g := Seed.moves p.incidence p.moves
  have h := Seed.moves q.incidence q.moves
  obtain ⟨_,ac⟩ := p.product (product_axes l).1 (cor_axes s t c).1
  obtain ⟨_,ad⟩ := p.product (product_axes l).1 (cor_axes s t d).1
  obtain ⟨_,ac'⟩ := q.product (product_axes r).1 (cor_axes s t c).2
  obtain ⟨_,ad'⟩ := q.product (product_axes r).1 (cor_axes s t d).2
  obtain ⟨_,neg⟩ := g.solve p.origin (product_axis ad) (zero_axis p.origin)
  obtain ⟨_,neg'⟩ := h.solve q.origin (product_axis ad') (zero_axis q.origin)
  have oz := g.commute p.origin (g.plus_zero (product_axis l) p.origin)
  have oz' := h.commute q.origin (h.plus_zero (product_axis r) q.origin)
  exact cor_disp_add s t (cor_disp_neg s t (cor_disp_scale s t i d ad ad') neg neg')
    (cor_disp_scale s t i c ac ac')
    (add_chain p (g.commute p.origin neg) (p.left_dist u ad l ac) oz)
    (add_chain q (h.commute q.origin neg') (q.left_dist v ad' r ac') oz')

/-- A common seed using only contact, the recovered operations, and
    induction under the simultaneous unit step. -/
theorem cor_seed (s : Start Q e f o) (t : Start R E F O) :
    ∃ T, cor_part Q e f o R E F O T := by
  have p := s.1.spine
  have q := t.1.spine
  have g := Seed.moves p.incidence p.moves
  have h := Seed.moves q.incidence q.moves
  have eo := g.plus_zero (a:=e) (.inl rfl) p.origin
  have eo' := h.plus_zero (a:=E) (.inl rfl) q.origin
  refine ⟨cor_disp Q e f o R E F O,
    ⟨o,o,O,O,cor_origin,cor_origin,
      g.plus_zero (zero_axis p.origin) p.origin,h.plus_zero (zero_axis q.origin) q.origin⟩,
    ⟨e,o,E,O,cor_next cor_origin eo eo',cor_origin,g.commute p.origin eo,h.commute q.origin eo'⟩,
    ?_,fun i j l r => cor_disp_add s t i j l r,fun i l r => cor_disp_neg s t i l r,
    fun i j l r => cor_disp_times s t i j l r,?_⟩
  · rintro _ _ ⟨_,_,_,_,a,b,u,v⟩
    obtain ⟨xa,ya⟩ := cor_mark_pos s t a
    obtain ⟨xb,yb⟩ := cor_mark_pos s t b
    exact ⟨norm_fixed_gap p (norm_square_fixed p xb) (norm_square_fixed p xa) u,
      norm_fixed_gap q (norm_square_fixed q yb) (norm_square_fixed q ya) v⟩
  rintro _ _ ⟨_,_,_,_,a,b,u,v⟩
  exact (cor_gap p u).symm.trans ((cor_mark_le s t b a).trans (cor_gap q v))

#print axioms cor_disp_times
#print axioms cor_seed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

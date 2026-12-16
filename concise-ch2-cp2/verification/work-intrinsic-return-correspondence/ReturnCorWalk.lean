import ReturnCorMarks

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
theorem cor_mark_add (s : Start Q e f o) (t : Start R E F O)
    (i : cor_mark Q e f o R E F O a a') (j : cor_mark Q e f o R E F O b b')
    (ab : Plus Q e f a b c) (cd : Plus R E F a' b' c') :
    cor_mark Q e f o R E F O c c' := by
  have p := s.1.spine
  have q := t.1.spine
  have g := Seed.moves p.incidence p.moves
  have w := Seed.moves q.incidence q.moves
  obtain ⟨h,k⟩ := cor_mark_pos s t j
  have rb := (norm_square_fixed p h).1
  have rt := (norm_square_fixed q k).1
  refine i (fun x y => ∀ {z u}, Plus Q e f x b z → Plus R E F y b' u →
    cor_mark Q e f o R E F O z u) ?_ ?_ ab cd
  · intro _ _ u v
    have l := p.incidence.single p.moves (g.commute p.origin (g.plus_zero rb p.origin)) u
    have r := q.incidence.single q.moves (w.commute q.origin (w.plus_zero rt q.origin)) v
    exact l ▸ r ▸ j
  intro _ _ _ _ ih l r _ _ u v
  obtain ⟨_,x⟩ := g.sum_exists p.origin
    ((p.incidence.projective_plus p.moves _ _ _).mpr l).2.1 rb
  obtain ⟨_,y⟩ := w.sum_exists q.origin
    ((q.incidence.projective_plus q.moves _ _ _).mpr r).2.1 rt
  exact cor_next (ih x y) (add_chain p l x u) (add_chain q r y v)

theorem cor_mark_product (s : Start Q e f o) (t : Start R E F O)
    (i : cor_mark Q e f o R E F O a a') (j : cor_mark Q e f o R E F O b b')
    (ab : Times Q e f a b c) (cd : Times R E F a' b' c') :
    cor_mark Q e f o R E F O c c' := by
  have p := s.1.spine
  have q := t.1.spine
  obtain ⟨h,k⟩ := cor_mark_pos s t j
  have rb := (norm_square_fixed p h).1
  have rt := (norm_square_fixed q k).1
  refine i (fun x y => ∀ {z u}, Times Q e f x b z → Times R E F y b' u →
    cor_mark Q e f o R E F O z u) ?_ ?_ ab cd
  · intro _ _ u v
    obtain rfl := p.incidence.rays.single u (p.times_zero_left rb)
    obtain rfl := q.incidence.rays.single v (q.times_zero_left rt)
    exact cor_origin
  intro _ _ _ _ ih l r _ _ u v
  obtain ⟨_,x⟩ := p.product ((p.incidence.projective_plus p.moves _ _ _).mpr l).2.1 rb
  obtain ⟨_,y⟩ := q.product ((q.incidence.projective_plus q.moves _ _ _).mpr r).2.1 rt
  exact cor_mark_add s t j (ih x y) (p.right_dist l (p.unit_left rb) x u)
    (q.right_dist r (q.unit_left rt) y v)

#print axioms cor_mark_add
#print axioms cor_mark_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

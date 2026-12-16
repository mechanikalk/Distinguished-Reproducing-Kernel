import ReturnCorOrder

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
/-- Move by the recovered unit on both axes. The length of the walk is
    neither named nor indexed by an external number type. -/
def cor_mark (Q : X → X → Prop) (e f o : X) (R : Y → Y → Prop) (E F O : Y)
    (a : X) (i : Y) : Prop :=
  ∀ U : X → Y → Prop, U o O →
    (∀ {b j c k}, U b j → Plus Q e f e b c → Plus R E F E j k → U c k) → U a i

theorem cor_origin : cor_mark Q e f o R E F O o O := fun _ z _ => z

theorem cor_next (i : cor_mark Q e f o R E F O a a')
    (l : Plus Q e f e a b) (r : Plus R E F E a' b') : cor_mark Q e f o R E F O b b' :=
  fun _ z step => step (i _ z @step) l r

theorem cor_case (i : cor_mark Q e f o R E F O a a') :
    (a = o ∧ a' = O) ∨ ∃ b j, cor_mark Q e f o R E F O b j ∧
      Plus Q e f e b a ∧ Plus R E F E j a' := by
  refine (i (fun x y => cor_mark Q e f o R E F O x y ∧ ((x = o ∧ y = O) ∨
    ∃ b j, cor_mark Q e f o R E F O b j ∧ Plus Q e f e b x ∧ Plus R E F E j y))
    ⟨cor_origin,.inl ⟨rfl,rfl⟩⟩ ?_).2
  intro _ _ _ _ u l r
  exact ⟨cor_next u.1 l r,.inr ⟨_,_,u.1,l,r⟩⟩

theorem cor_mark_pos (s : Start Q e f o) (t : Start R E F O)
    (i : cor_mark Q e f o R E F O a a') :
    SquareValue Q e f a ∧ SquareValue R E F a' := by
  have p := s.1.spine
  have q := t.1.spine
  refine i (fun x y => SquareValue Q e f x ∧ SquareValue R E F y)
    ⟨⟨o,o,adjoint_zero p,p.times_zero_left (zero_axis p.origin)⟩,
      ⟨O,O,adjoint_zero q,q.times_zero_left (zero_axis q.origin)⟩⟩ ?_
  intro _ _ _ _ u l r
  exact ⟨square_sum p s.from_contact (unit_square p) u.1 l,
    square_sum q t.from_contact (unit_square q) u.2 r⟩

theorem cor_mark_min (p : Spine Q e f o) (sx : SquareValue Q e f x) :
    NormBelow Q e f o x := by
  have g := Seed.moves p.incidence p.moves
  exact ⟨x,sx,g.commute p.origin (g.plus_zero (norm_square_fixed p sx).1 p.origin)⟩

theorem cor_mark_strict (p : Spine Q e f o) (sx : SquareValue Q e f x)
    (sy : SquareValue Q e f y) (l : Plus Q e f e x y) (h : NormBelow Q e f y o) : False := by
  have eq := norm_antisymm p h (cor_mark_min p sy)
  have z := (positive_cancel p (unit_square p) sx (eq ▸ l : Plus Q e f e x o)).1
  exact p.unit (z.symm ▸ p.origin)

theorem cor_mark_le (s : Start Q e f o) (t : Start R E F O)
    (i : cor_mark Q e f o R E F O a a') (j : cor_mark Q e f o R E F O b b') :
    NormBelow Q e f a b ↔ NormBelow R E F a' b' := by
  have p := s.1.spine
  have q := t.1.spine
  refine (i (fun x y => cor_mark Q e f o R E F O x y ∧ ∀ {b b'}, cor_mark Q e f o R E F O b b' →
    (NormBelow Q e f x b ↔ NormBelow R E F y b')) ⟨cor_origin,?_⟩ ?_).2 j
  · intro b b' v
    exact ⟨fun _ => cor_mark_min q (cor_mark_pos s t v).2,
      fun _ => cor_mark_min p (cor_mark_pos s t v).1⟩
  intro x y u v ih l r
  refine ⟨cor_next ih.1 l r,?_⟩
  intro z w m
  rcases cor_case m with ⟨rfl,rfl⟩|⟨c,d,n,lc,rd⟩
  · obtain ⟨px,py⟩ := cor_mark_pos s t ih.1
    obtain ⟨pu,pv⟩ := cor_mark_pos s t (cor_next ih.1 l r)
    exact ⟨fun h => (cor_mark_strict p px pu l h).elim,
      fun h => (cor_mark_strict q py pv r h).elim⟩
  exact (norm_add_iff p l lc).trans ((ih.2 n).trans (norm_add_iff q r rd).symm)

#print axioms cor_mark
#print axioms cor_origin
#print axioms cor_next
#print axioms cor_case
#print axioms cor_mark_pos
#print axioms cor_mark_min
#print axioms cor_mark_strict
#print axioms cor_mark_le
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

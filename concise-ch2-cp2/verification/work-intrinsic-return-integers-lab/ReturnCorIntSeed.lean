import ReturnCorIntDifferences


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

open NativeIncidencePlane (Numeral)
variable {α β γ δ : Nat}

theorem cor_int_diff_zero (p : Spine Q e f o) : cor_int_diff Q e f 0 0 o :=
  ⟨o,o,p.origin,p.origin,(Seed.moves p.incidence p.moves).plus_zero (zero_axis p.origin) p.origin⟩

theorem cor_int_diff_one (p : Spine Q e f o) : cor_int_diff Q e f 1 0 e := by
  have m := Seed.moves p.incidence p.moves
  have oe := m.commute p.origin (m.plus_zero (a:=e) (.inl rfl) p.origin)
  exact ⟨e,o,⟨o,p.origin,oe⟩,p.origin,oe⟩

/-- Pair signed displacements by two shared iteration counts. The comparison of
    signs follows from the recovered order of those finite marks in each frame. -/
theorem cor_seed (s : Start Q e f o) (t : Start R E F O) :
    ∃ T, cor_part Q e f o R E F O T := by
  have p := s.1.spine
  have q := t.1.spine
  refine ⟨fun x y => ∃ α β, cor_int_diff Q e f α β x ∧ cor_int_diff R E F α β y,
    ⟨0,0,cor_int_diff_zero p,cor_int_diff_zero q⟩,⟨1,0,cor_int_diff_one p,cor_int_diff_one q⟩,?_,?_,?_,?_,?_⟩
  · rintro x y ⟨_,_,hx,hy⟩
    exact ⟨cor_int_diff_fixed p hx,cor_int_diff_fixed q hy⟩
  · rintro _ _ _ _ _ _ ⟨_,_,hx,hi⟩ ⟨_,_,hy,hj⟩ u v
    exact ⟨_,_,cor_int_diff_add p hx hy u,cor_int_diff_add q hi hj v⟩
  · rintro _ _ _ _ ⟨_,_,hx,hi⟩ u v
    exact ⟨_,_,cor_int_diff_neg p hx u,cor_int_diff_neg q hi v⟩
  · rintro _ _ _ _ _ _ ⟨_,_,hx,hi⟩ ⟨_,_,hy,hj⟩ u v
    exact ⟨_,_,cor_int_diff_mul p hx hy u,cor_int_diff_mul q hi hj v⟩
  rintro x y ⟨_,_,hx,hy⟩
  exact (cor_int_diff_sign s hx).trans (cor_int_diff_sign t hy).symm

#print axioms cor_int_diff_zero
#print axioms cor_int_diff_one
#print axioms cor_seed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint


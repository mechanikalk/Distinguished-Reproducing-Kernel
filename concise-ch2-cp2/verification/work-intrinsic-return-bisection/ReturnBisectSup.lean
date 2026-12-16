import ReturnBisectLogic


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

/-- A decided upper-bound test on the fixed line suffices. No enumeration
    of U or witness for failure of an upper bound is required. -/
theorem dy_sup (h : rf_law Q e o) (s : Start Q e f o) (full : dy_full Q e o)
    (pop : ∃ z, U z)
    (inside : ∀ z, U z → Adjoint Q e f z z ∧ NormBelow Q e f o z ∧ NormBelow Q e f z e)
    (dec : ∀ m, Adjoint Q e f m m →
      (∀ z, U z → NormBelow Q e f z m) ∨ ¬ (∀ z, U z → NormBelow Q e f z m)) :
    ∃ x, lub_upper Q e f U x ∧ ∀ t, lub_upper Q e f U t → NormBelow Q e f x t := by
  have p := s.1.spine
  have test := norm_test p s.from_contact
  obtain ⟨W,path,move⟩ := dy_choose s (fun _ m => ∀ z, U z → NormBelow Q e f z m)
    (fun _ => dec)
  have bound (n : Nat) (a b : X) (ab : W n a b) :
      (∀ z, U z → NormBelow Q e f z b) ∧
      (∀ t, lub_upper Q e f U t → NormBelow Q e f a t) := by
    induction n generalizing a b with
    | zero =>
      obtain ⟨_,_,_,pin⟩ := path.2.1 0
      obtain ⟨rfl,rfl⟩ := pin o e path.1
      obtain ⟨rfl,rfl⟩ := pin a b ab
      obtain ⟨z,hz⟩ := pop
      exact ⟨fun w hw => (inside w hw).2.2,
        fun _ top => norm_trans p s.from_contact (inside z hz).2.1 (top.2 z hz)⟩
    | succ n ih =>
      obtain ⟨c,d,cd,_⟩ := path.2.1 n
      obtain ⟨hi,lo⟩ := ih c d cd
      obtain ⟨m,fm,_,_,side⟩ := move n c d a b cd ab
      rcases side with ⟨yes,rfl,rfl⟩ | ⟨no,rfl,rfl⟩
      · exact ⟨yes,lo⟩
      refine ⟨hi,?_⟩
      intro t top
      rcases lub_total h s fm top.1 with mt|tm
      · exact mt
      exact False.elim (no (fun z hz => norm_trans p s.from_contact (top.2 z hz) tm))
  obtain ⟨x,mx,only⟩ := full W path
  have fx := norm_square_fixed p (lub_cone s ((test _ _).mp (mx 0 o e path.1).1))
  refine ⟨x,⟨fx,?_⟩,?_⟩
  · intro z hz
    rcases lub_total h s (inside z hz).1 fx with zx|xz
    · exact zx
    have eq : z=x := by
      apply only
      intro n a b ab
      exact ⟨(test _ _).mpr (norm_trans p s.from_contact ((test _ _).mp (mx n a b ab).1) xz),
        (test _ _).mpr ((bound n a b ab).1 z hz)⟩
    subst z
    exact norm_refl p fx.1
  intro t top
  rcases lub_total h s fx top.1 with xt|tx
  · exact xt
  have eq : t=x := by
    apply only
    intro n a b ab
    exact ⟨(test _ _).mpr ((bound n a b ab).2 t top),
      (test _ _).mpr (norm_trans p s.from_contact tx ((test _ _).mp (mx n a b ab).2))⟩
  subst t
  exact norm_refl p fx.1

#print axioms dy_sup
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

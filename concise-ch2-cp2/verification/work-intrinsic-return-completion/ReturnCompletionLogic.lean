import ReturnCompletionTable
import ReturnCompletionNest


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

/-- A predicate of just two possible readings. It always contains zero.
    The second value occurs exactly when P has a proof. -/
def lub_binary (o a : X) (P : Prop) (x : X) := x=o ∨ (x=a ∧ P)

theorem lub_binary_bound (s : Start Q e f o) (ax : Adjoint Q e f x x)
    (ox : NormLess Q e o x) (P : Prop) : lub_upper Q e f (lub_binary o x P) x := by
  refine ⟨ax,?_⟩
  rintro z (rfl|⟨rfl,_⟩)
  · exact lub_le s ox
  exact norm_refl s.1.spine ax.1

/-- On two values the existence of a supremum has exactly the
    strength of weak excluded middle for the membership proposition. -/
theorem lub_binary_iff (h : rf_law Q e o) (s : Start Q e f o)
    (ax : Adjoint Q e f x x) (ox : NormLess Q e o x) (P : Prop) :
    (∃ a, lub_upper Q e f (lub_binary o x P) a ∧
      ∀ b, lub_upper Q e f (lub_binary o x P) b → NormBelow Q e f a b) ↔
    (¬ P ∨ ¬ ¬ P) := by
  have p := s.1.spine
  have empty (np : ¬ P) : lub_upper Q e f (lub_binary o x P) o := by
    refine ⟨adjoint_zero p,?_⟩
    rintro y (rfl|⟨_,t⟩)
    · exact norm_refl p (zero_axis p.origin)
    exact False.elim (np t)
  constructor
  · rintro ⟨a,bound,least⟩
    rcases lub_cases h s (adjoint_zero p) bound.1 with oa|ao
    · exact .inr (fun np => lub_absurd s oa (least o (empty np)))
    exact .inl (fun t => lub_absurd s ox
      (norm_trans p s.from_contact (bound.2 _ (.inr ⟨rfl,t⟩)) ao))
  rintro (np|nnp)
  · exact ⟨o,empty np,fun _ b => b.2 _ (.inl rfl)⟩
  refine ⟨x,lub_binary_bound s ax ox P,?_⟩
  intro a b
  exact (lub_cases h s b.1 ax).resolve_left fun l =>
    nnp (fun t => lub_absurd s l (b.2 _ (.inr ⟨rfl,t⟩)))

/-- Requiring the bound itself to occur for this binary predicate
    has the full excluded-middle strength for P. -/
theorem lub_max_iff (s : Start Q e f o) (ax : Adjoint Q e f x x)
    (ox : NormLess Q e o x) (P : Prop) :
    (∃ a, lub_binary o x P a ∧ lub_upper Q e f (lub_binary o x P) a) ↔ P ∨ ¬ P := by
  constructor
  · rintro ⟨a,(rfl|⟨_,t⟩),up⟩
    · exact .inr fun t => lub_absurd s ox (up.2 _ (.inr ⟨rfl,t⟩))
    exact .inl t
  rintro (t|np)
  · exact ⟨x,.inr ⟨rfl,t⟩,lub_binary_bound s ax ox P⟩
  refine ⟨o,.inl rfl,adjoint_zero s.1.spine,?_⟩
  rintro y (rfl|⟨_,p⟩)
  · exact norm_refl s.1.spine (zero_axis s.1.spine.origin)
  exact False.elim (np p)

theorem lub_weak_em (h : rf_solution Q e K L) (c : lub_table K e) (P : Prop) :
    ¬ P ∨ ¬ ¬ P := by
  obtain ⟨_,_,_,_,O,u⟩ := cx_source h
  have s := u.2.1
  obtain ⟨x,ax,ox,xe⟩ := lub_nest_half s
  apply (lub_binary_iff u.1 s ax ox P).mp
  apply (lub_interval_iff u.1 s).mp ((lub_frame h u).mp c) _ _ ⟨O,.inl rfl⟩
  rintro z (rfl|⟨rfl,_⟩)
  · exact ⟨adjoint_zero s.1.spine,norm_refl s.1.spine (zero_axis s.1.spine.origin),
      norm_strict_left s.1.spine s.from_contact ox (lub_le s xe)⟩
  exact ⟨ax,lub_le s ox,xe⟩

#print axioms lub_binary
#print axioms lub_binary_bound
#print axioms lub_binary_iff
#print axioms lub_max_iff
#print axioms lub_weak_em
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

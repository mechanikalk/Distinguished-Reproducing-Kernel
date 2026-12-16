import ReturnCompletionDecided
import ReturnCompletionInterval
import ReturnCompletionLogic
import ReturnCompletionDensity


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

/-- The generated points lying below some member of U, with the
    existence assertion under double negation. -/
def lub_split_cut (Q : X → X → Prop) (e f o : X) (U : X → Prop) (a : X) : Prop :=
  cb_constructible Q e f o a ∧ ¬ ¬ ∃ x, U x ∧ NormBelow Q e f a x

/-- Weak excluded middle suffices to decide membership at generated
    points, even when membership in U is arbitrary. -/
theorem lub_split_decide (em : ∀ P : Prop, ¬ P ∨ ¬ ¬ P)
    (ca : cb_constructible Q e f o a) :
    lub_split_cut Q e f o U a ∨ ¬ lub_split_cut Q e f o U a := by
  rcases em (∃ x, U x ∧ NormBelow Q e f a x) with no|yes
  · exact .inr (fun k => k.2 no)
  exact .inl ⟨ca,yes⟩

/-- The original predicate and its generated lower cut have the same
    upper bounds. A gap above a proposed bound would admit a generated
    point in the cut strictly above that bound. -/
theorem lub_split_upper (h : rf_law Q e o) (s : Start Q e f o)
    (p : lub_dense Q e f o) (fixed : ∀ x, U x → Adjoint Q e f x x) (b : X) :
    lub_upper Q e f U b ↔ lub_upper Q e f (lub_split_cut Q e f o U) b := by
  constructor
  · rintro ⟨ab,bound⟩
    refine ⟨ab,?_⟩
    rintro a ⟨ca,below⟩
    rcases lub_decide_le h s (cb_real s ca) ab with le|no
    · exact le
    exact False.elim (below (fun ⟨x,hx,ax⟩ =>
      no (norm_trans s.1.spine s.from_contact ax (bound x hx))))
  rintro ⟨ab,bound⟩
  refine ⟨ab,?_⟩
  intro x hx
  rcases lub_cases h s ab (fixed x hx) with lt|le
  · apply False.elim
    apply p ab (fixed x hx) lt
    intro a ca ba ax
    exact lub_absurd s ba (bound a ⟨ca,fun no => no ⟨x,hx,lub_le s ax⟩⟩)
  exact le

/-- The lower endpoint supplies a generated member of the cut, and
    the unit bounds it. Thus no choice of a witness inside a strict
    gap is needed to invoke completeness for decided predicates. -/
theorem lub_split_interval (h : rf_law Q e o) (s : Start Q e f o)
    (c : lub_decided Q e f o) (em : ∀ P : Prop, ¬ P ∨ ¬ ¬ P) :
    lub_interval Q e f o := by
  intro U inside pop
  obtain ⟨x,hx⟩ := pop
  have lo : lub_split_cut Q e f o U o := ⟨cb_zero,fun no => no ⟨x,hx,(inside x hx).2.1⟩⟩
  have hi : lub_upper Q e f U e :=
    ⟨adjoint_unit s.1.spine,fun y hy => lub_le s (inside y hy).2.2⟩
  have eq := lub_split_upper h s (lub_decided_dense h s c) (U:=U) (fun y hy => (inside y hy).1)
  obtain ⟨a,up,least⟩ := c (lub_split_cut Q e f o U) (fun _ u => u.1)
    (fun _ ca => lub_split_decide em ca) ⟨o,lo⟩ ⟨e,(eq e).mp hi⟩
  exact ⟨a,(eq a).mpr up,fun b ub => least b ((eq b).mp ub)⟩

/-- A complete fixed line must also settle the upper bound of each
    binary predicate, which entails weak excluded middle. -/
theorem lub_split_binary (h : rf_law Q e o) (s : Start Q e f o)
    (c : lub_complete Q e f) (P : Prop) : ¬ P ∨ ¬ ¬ P := by
  obtain ⟨x,ax,ox,_⟩ := lub_nest_half s
  apply (lub_binary_iff h s ax ox P).mp
  apply c (lub_binary o x P) _ ⟨o,.inl rfl⟩ ⟨x,lub_binary_bound s ax ox P⟩
  rintro _ (rfl|⟨rfl,_⟩)
  · exact adjoint_zero s.1.spine
  exact ax

/-- The full upper-bound property splits into the decided generated
    case and an explicit logical principle. -/
theorem lub_split (h : rf_law Q e o) (s : Start Q e f o) :
    lub_complete Q e f ↔ lub_decided Q e f o ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P) := by
  constructor
  · exact fun c => ⟨lub_decided_of s c,lub_split_binary h s c⟩
  exact fun ⟨c,em⟩ => (lub_interval_iff h s).mpr (lub_split_interval h s c em)

#print axioms lub_split_cut
#print axioms lub_split_decide
#print axioms lub_split_upper
#print axioms lub_split_interval
#print axioms lub_split_binary
#print axioms lub_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

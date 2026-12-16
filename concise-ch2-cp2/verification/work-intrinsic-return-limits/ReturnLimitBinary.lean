import ReturnLimitStrict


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

/-- On two readings, sequential completeness is exactly weak limited
    omniscience. The initial zero ensures the set of terms is inhabited. -/
theorem lim_binary (h : rf_law Q e o) (s : Start Q e f o)
    (ax : Adjoint Q e f x x) (ox : NormLess Q e o x) :
    lim_wlpo ↔ ∀ P : Nat → Prop, (∀ n, P n ∨ ¬ P n) →
      ∃ a, lub_upper Q e f (lub_binary o x (∃ n, P n)) a ∧
        ∀ b, lub_upper Q e f (lub_binary o x (∃ n, P n)) b → NormBelow Q e f a b := by
  constructor
  · intro w P dec
    apply (lub_binary_iff h s ax ox _).mpr
    exact (w P dec).elim (fun no => .inl (fun ⟨n,p⟩ => no n p))
      (fun yes => .inr (fun no => yes (fun n p => no ⟨n,p⟩)))
  intro f P dec
  exact ((lub_binary_iff h s ax ox _).mp (f P dec)).elim
    (fun no => .inl (fun n p => no ⟨n,p⟩))
    (fun yes => .inr (fun no => yes (fun ⟨n,p⟩ => no n p)))

/-- Derive the logical consequence without any listing of the generated
    scalars, using only the tests on compact readings. -/
theorem lim_strict_logic (h : rf_law Q e o) (s : Start Q e f o)
    (r : lim_strict Q e f o) : lim_wlpo := by
  obtain ⟨x,fx,ox,_⟩ := lub_nest_half s
  apply (lim_binary h s fx ox).mpr
  intro P dec
  let S : Nat → X → Prop := fun n y => match n with
    | 0 => y=o
    | m+1 => (P m ∧ y=x) ∨ (¬ P m ∧ y=o)
  have seq : lim_sequence S := by
    intro n
    cases n with
    | zero => exact ⟨o,rfl,fun _ a => a⟩
    | succ n =>
      rcases dec n with t|u
      · exact ⟨x,.inl ⟨t,rfl⟩,fun _ a => (Or.resolve_right a (fun p => p.1 t)).2⟩
      exact ⟨o,.inr ⟨u,rfl⟩,fun _ a => (Or.resolve_left a (fun p => u p.1)).2⟩
  have image (z : X) : (∃ n, S n z) ↔ lub_binary o x (∃ n, P n) z := by
    constructor
    · rintro ⟨n,t⟩
      cases n with
      | zero => exact .inl t
      | succ i => exact Or.elim t (fun p => .inr ⟨p.2,i,p.1⟩) (fun p => .inl p.2)
    exact fun | .inl a => ⟨0,a⟩ | .inr ⟨a,n,t⟩ => ⟨n+1,.inl ⟨t,a⟩⟩
  have eq (z : X) : lub_upper Q e f (fun y => ∃ n, S n y) z ↔
      lub_upper Q e f (lub_binary o x (∃ n, P n)) z :=
    and_congr Iff.rfl (forall_congr' fun y => imp_congr (image y) Iff.rfl)
  have fixed : ∀ n z, S n z → Adjoint Q e f z z := by
    intro n z t
    rcases (image z).mp ⟨n,t⟩ with rfl|⟨rfl,_⟩
    · exact adjoint_zero s.1.spine
    exact fx
  obtain ⟨a,up,least⟩ := lim_recover h s (lim_weaken h s r) S seq fixed
    ⟨x,(eq x).mpr (lub_binary_bound s fx ox _)⟩
  exact ⟨a,(eq a).mp up,fun b ub => least b ((eq b).mpr ub)⟩

#print axioms lim_binary
#print axioms lim_strict_logic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

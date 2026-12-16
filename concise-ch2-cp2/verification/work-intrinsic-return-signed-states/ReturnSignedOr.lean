import ReturnSignedGates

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
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {G G' : (X → Prop) → X → Prop}

/-- Inclusion-exclusion expresses disjunction using only the recovered
    addition and multiplication of comparison states. -/
theorem sd_or (h : rf_law Q e o) (s : Start Q e f o) (P B : Prop) :
    sd_eq (mc_sum Q e f (sd_bit Q e f o P) (sd_bit Q e f o B))
      (mc_sum Q e f (sd_bit Q e f o (P ∧ B)) (sd_bit Q e f o (P ∨ B))) := by
  apply sd_cases h s (mc_sum_state s (pm_binary_pos s P).1 (pm_binary_pos s B).1)
    (mc_sum_state s (pm_binary_pos s (P ∧ B)).1 (pm_binary_pos s (P ∨ B)).1) P
  · intro yes
    have i := (sd_bit_eq h s B (P ∧ B)).mpr
      ⟨fun nb no => nb (fun b => no ⟨yes,b⟩),fun both no => both (fun j => no j.2)⟩
    have j := sd_trans (sd_bit_one s yes) (sd_symm (sd_bit_one s (Or.inl yes : P ∨ B)))
    exact sd_trans (sd_commute s) (sd_add i j)
  intro no
  have i := sd_trans ((pm_binary_zero s P).mpr no)
    (sd_symm ((pm_binary_zero s (P ∧ B)).mpr (fun j => no j.1)))
  have j := (sd_bit_eq h s B (P ∨ B)).mpr
    ⟨fun nb n => nb (fun b => n (.inr b)),fun any n => any (fun j => j.elim no n)⟩
  exact sd_add i j

theorem sd_or_unique (h : rf_law Q e o) (s : Start Q e f o) (P B : Prop) (u : mc_state Q e f U) :
    sd_eq (mc_sum Q e f (pm_mul Q e f o (sd_bit Q e f o P) (sd_bit Q e f o B)) U)
      (mc_sum Q e f (sd_bit Q e f o P) (sd_bit Q e f o B)) ↔ sd_eq U (sd_bit Q e f o (P ∨ B)) := by
  have ab := sd_and h s P B
  have add := sd_or h s P B
  constructor
  · intro eq
    exact sd_cancel_of_inv s (pm_binary_pos s (P ∧ B)).1 u (pm_binary_pos s (P ∨ B)).1
      (sd_bit_inv h s (P ∧ B)) (sd_trans (sd_add (sd_symm ab) sd_refl) (sd_trans eq add))
  exact fun eq => sd_trans (sd_add ab eq) (sd_symm add)

theorem sd_bit_stable (h : rf_law Q e o) (s : Start Q e f o) (P : Prop)
    (stable : ¬ ¬ P → P) : sd_bit Q e f o P e ↔ P :=
  (sd_bit_read h s P).trans ⟨stable,fun p n => n p⟩

/-- Reading arbitrary propositions back without double negation is
    equivalent to excluded middle. -/
theorem sd_reflection (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ P : Prop, sd_bit Q e f o P e → P) ↔ (∀ P : Prop, P ∨ ¬ P) := by
  constructor
  · intro reflect P
    apply reflect
    exact (sd_bit_read h s (P ∨ ¬ P)).mpr (fun no => no (.inr (fun p => no (.inl p))))
  intro dec P hit
  exact (dec P).resolve_right ((sd_bit_read h s P).mp hit)

theorem sd_bit_present (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ P : Prop, mc_real Q e f (sd_bit Q e f o P)) ↔
      (∀ P : Prop, ¬ P ∨ ¬ ¬ P) := by
  constructor
  · intro all P
    obtain ⟨x,fx,eq⟩ := all P
    rcases lub_decide_le h s (adjoint_unit s.1.spine) fx with ex|miss
    · exact .inr ((sd_bit_read h s P).mp ((eq e).mpr ex))
    exact .inl (fun yes => miss ((eq e).mp
      (mc_in (adjoint_unit s.1.spine) (.inr ⟨rfl,yes⟩))))
  intro wem P
  rcases wem P with n|nn
  · exact ⟨o,adjoint_zero s.1.spine,(pm_binary_zero s P).mpr n⟩
  exact ⟨e,adjoint_unit s.1.spine,(sd_bit_top h s P).mpr nn⟩

#print axioms sd_or
#print axioms sd_or_unique
#print axioms sd_bit_stable
#print axioms sd_reflection
#print axioms sd_bit_present
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

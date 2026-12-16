import ReturnSignedCost
import ReturnSignedPoint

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

/-- A product equal to zero contradicts simultaneous nonvanishing
    constructively. Producing a disjunction between the zero factors
    has the exact strength of weak excluded middle. -/
theorem sd_domain_cost (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) :
    (∀ U V, mc_state Q e f U → mc_state Q e f V → sd_eq (sd_mul Q e f o U V) (mc_point Q e f o) →
      sd_eq U (mc_point Q e f o) ∨ sd_eq V (mc_point Q e f o)) ↔
    (∀ P : Prop, ¬ P ∨ ¬ ¬ P) := by
  constructor
  · intro split P
    have u := (pm_binary_pos s P).1
    have v := (pm_binary_pos s (¬ P)).1
    have z := (pm_zero_pos s).1
    apply Or.imp (pm_binary_zero s P).mp (pm_binary_zero s (¬ P)).mp
    apply split _ _ u v
    apply sd_stable h s (sd_product h s nh u v) z
    intro bad
    have no : ¬ P := by
      intro yes
      have eq := (pm_binary_zero s (¬ P)).mpr (fun notp => notp yes)
      exact bad (sd_trans (sd_congr h s nh u v sd_refl eq)
        (sd_zero_map h s nh (sd_left h s nh u)))
    exact bad (sd_trans (sd_congr h s nh u v ((pm_binary_zero s P).mpr no) sd_refl)
      (sd_zero_map h s nh (sd_right h s nh v)))
  intro wem U V u v prod
  rcases (sd_decide_cost h s).mpr wem _ _ u (pm_zero_pos s).1 with zero|nz
  · exact .inl zero
  exact .inr (sd_no_torsion h s nh u v prod nz)

theorem sd_representation (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ U, mc_state Q e f U → mc_real Q e f U) ↔ lub_complete Q e f := by
  constructor
  · intro all
    exact (pm_complete h s).mp (fun _ u => all _ u.1)
  intro complete U u
  obtain ⟨x,top,least⟩ := complete U (fun _ ux => mc_fixed u ux) u.1 u.2.1
  have ux := (u.2.2 x).mpr ⟨top.1,least⟩
  exact ⟨x,top.1,fun z => ⟨top.2 z,mc_down s u ux⟩⟩

theorem sd_frame_representation (p : rf_solution Q e K L) (m : cx_frame K e R E F O) :
    (∀ U, mc_state R E F U → mc_real R E F U) ↔
      rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P) := by
  have h := m.1
  have s := m.2.1
  have chain := rv_frame p m
  exact (sd_representation h s).trans ((sd_direct h s).trans (and_congr chain.symm Iff.rfl))

theorem sd_frame_unbounded (p : rf_solution Q e K L) (m : cx_frame K e R E F O)
    (t : rv_return K) : hr_unbounded R E F :=
  (hr_single_iff m.1 m.2.1).mp (hr_split.mp ((rv_frame p m).mp t)).2

/-- Under bounded-history return, splitting a zero product on signed
    states is equivalent to representing every state by a point. -/
theorem sd_frame_domain (p : rf_solution Q e K L) (m : cx_frame K e R E F O)
    (t : rv_return K) :
    (∀ U V, mc_state R E F U → mc_state R E F V →
      sd_eq (sd_mul R E F O U V) (mc_point R E F O) →
      sd_eq U (mc_point R E F O) ∨ sd_eq V (mc_point R E F O)) ↔
    (∀ U, mc_state R E F U → mc_real R E F U) :=
  (sd_domain_cost m.1 m.2.1 (sd_frame_unbounded p m t)).trans
    ((Iff.intro (fun wem => ⟨t,wem⟩) And.right).trans (sd_frame_representation p m).symm)

#print axioms sd_domain_cost
#print axioms sd_representation
#print axioms sd_frame_representation
#print axioms sd_frame_unbounded
#print axioms sd_frame_domain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

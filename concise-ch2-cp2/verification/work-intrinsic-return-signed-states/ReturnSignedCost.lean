import ReturnSignedInverse
import ReturnSignedLogic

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

/-- Under the bound by marks, inverting from a negative test instead
    of a witnessed separation has exactly the same search cost for
    signed states and for the original positive cone. -/
theorem sd_inverse_cost (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f) :
    (∀ U, mc_state Q e f U → ¬ sd_eq U (mc_point Q e f o) →
       ∃ V, mc_state Q e f V ∧ sd_eq (sd_mul Q e f o U V) (mc_point Q e f e)) ↔ pm_monotone_search := by
  have nh := hr_bound_excludes s bd
  constructor
  · intro all
    apply (pm_inverse_cost h s bd).mp
    intro U u nonzero
    obtain ⟨V,v,inv⟩ := all _ u.1 nonzero
    have b := sd_inverse_pos h s nh u v inv
    exact ⟨V,b,sd_trans (sd_symm (sd_positive h s nh u b)) inv⟩
  intro search U u nonzero
  have square := sd_square h s nh u
  have live : pm_live Q e o (sd_mul Q e f o U U) :=
    (pm_live_cost h s bd).mpr search _ square (fun miss =>
      nonzero ((sd_reduced h s nh u).mp ((pm_zero_iff h s square).mpr miss)))
  obtain ⟨V,v,inv,_⟩ := (sd_inverse h s nh u).mp live
  exact ⟨_,v,inv⟩

theorem sd_total_cost (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ U V, mc_state Q e f U → mc_state Q e f V → (∀ x, U x → V x) ∨ ∀ x, V x → U x) ↔
    (∀ P : Prop, ¬ P ∨ ¬ ¬ P) := by
  constructor
  · intro all
    exact (pm_total_cost h s).mp (fun _ _ u v => all _ _ u.1 v.1)
  intro wem U V u v
  rcases wem (∀ x, U x → V x) with no|nn
  · exact .inr (pm_reverse_sub h s u v no)
  exact .inl (fun _ ux => pm_member_stable h s v (mc_fixed u ux)
    (fun miss => nn (fun sub => miss (sub _ ux))))

theorem sd_decide_cost (h : rf_law Q e o) (s : Start Q e f o) :
    (∀ U V, mc_state Q e f U → mc_state Q e f V → sd_eq U V ∨ ¬ sd_eq U V) ↔
    (∀ P : Prop, ¬ P ∨ ¬ ¬ P) := by
  constructor
  · intro all
    exact (pm_zero_cost h s).mp (fun _ u => all _ _ u.1 (pm_zero_pos s).1)
  intro wem U V u v
  exact (wem (sd_eq U V)).elim Or.inr (fun nn => .inl (sd_stable h s u v nn))

theorem sd_no_torsion (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) (v : mc_state Q e f V) (prod : sd_eq (sd_mul Q e f o U V) (mc_point Q e f o))
    (nz : ¬ sd_eq U (mc_point Q e f o)) : sd_eq V (mc_point Q e f o) := by
  have z := (pm_zero_pos s).1
  apply sd_stable h s v z
  intro bad
  apply nz
  apply (sd_reduced h s nh u).mp
  apply (pm_zero_iff h s (sd_square h s nh u)).mpr
  intro live
  obtain ⟨W,w,_,inv,_⟩ := (sd_inverse h s nh u).mp live
  exact bad (sd_trans (sd_symm (sd_undo h s nh w u v inv))
    (sd_trans (sd_congr h s nh w (sd_product h s nh u v) sd_refl prod)
      (sd_zero_map h s nh (sd_left h s nh w))))

#print axioms sd_inverse_cost
#print axioms sd_total_cost
#print axioms sd_decide_cost
#print axioms sd_no_torsion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

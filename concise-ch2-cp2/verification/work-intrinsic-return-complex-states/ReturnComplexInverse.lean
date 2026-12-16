import ReturnComplexNorm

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
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

theorem cs_inverse_unique (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ)
    (inv : cs_eq (cs_mul Q e f o α β) (cs_one Q e f o)) (other : cs_eq (cs_mul Q e f o α γ) (cs_one Q e f o)) : cs_eq γ β := by
  have rev := cs_trans (cs_mul_comm h s nh v u) inv
  exact cs_trans (cs_symm (cs_undo h s nh v u w rev))
    (cs_trans (cs_mul_congr h s nh v (cs_mul_state h s nh u w) cs_refl other)
      (cs_unit h s nh v))

theorem cs_inverse_live (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β)
    (inv : cs_eq (cs_mul Q e f o α β) (cs_one Q e f o)) : pm_live Q e o (cs_norm Q e f o α) := by
  have c := cs_norm_congr h s nh (cs_mul_state h s nh u v) inv
  have one := sd_trans (sd_symm (cs_norm_mul h s nh u v)) (sd_trans c (cs_norm_one h s nh))
  exact pm_witness s (cs_norm_pos h s nh u) (cs_norm_pos h s nh v)
    ((one e).mpr (norm_refl s.1.spine (adjoint_unit s.1.spine).1))

/-- A positive member of the norm permits inversion by the adjoint
    divided by that norm. No sign test is needed on either component. -/
theorem cs_inverse (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) :
    pm_live Q e o (cs_norm Q e f o α) ↔ ∃ β, cs_state Q e f β ∧ cs_eq (cs_mul Q e f o α β) (cs_one Q e f o) ∧ cs_eq (cs_mul Q e f o β α) (cs_one Q e f o) ∧
      ∀ γ, cs_state Q e f γ → cs_eq (cs_mul Q e f o α γ) (cs_one Q e f o) → cs_eq γ β := by
  constructor
  · intro live
    have n := cs_norm_pos h s nh u
    obtain ⟨V,v,_,inv⟩ := sd_live_inverse h s nh n live
    have r := cs_real_state s v.1
    have a := cs_conj_state s u
    have b := cs_mul_state h s nh a r
    have i := cs_trans (cs_symm (cs_assoc h s nh u a r))
      (cs_mul_congr h s nh (cs_mul_state h s nh u a) r (cs_factor h s nh u) cs_refl)
    have j : cs_eq (cs_mul Q e f o α (cs_mul Q e f o (cs_conj Q e f o α) (cs_real Q e f o V))) (cs_one Q e f o) :=
      cs_trans i (cs_trans (cs_real_mul h s nh n.1 v.1)
        ⟨sd_trans (sd_positive h s nh n v) inv,sd_refl⟩)
    exact ⟨_,b,j,cs_trans (cs_mul_comm h s nh b u) j,
      fun _ w => cs_inverse_unique h s nh u b w j⟩
  rintro ⟨β,v,i,_⟩
  exact cs_inverse_live h s nh u v i

theorem cs_cancel (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (v : cs_state Q e f β) (w : cs_state Q e f γ)
    (live : pm_live Q e o (cs_norm Q e f o α)) (eq : cs_eq (cs_mul Q e f o α β) (cs_mul Q e f o α γ)) : cs_eq β γ := by
  obtain ⟨_,b,_,inv,_⟩ := (cs_inverse h s nh u).mp live
  exact cs_trans (cs_symm (cs_undo h s nh b u v inv))
    (cs_trans (cs_mul_congr h s nh b (cs_mul_state h s nh u v) cs_refl eq)
      (cs_undo h s nh b u w inv))

theorem cs_live_nonzero (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : cs_state Q e f α) (live : pm_live Q e o (cs_norm Q e f o α)) :
    ¬ cs_eq α (cs_zero Q e f o) :=
  fun eq => (pm_zero_iff h s (cs_norm_pos h s nh u)).mp
    ((cs_anisotropic h s nh u).mpr eq) live

#print axioms cs_inverse_unique
#print axioms cs_inverse_live
#print axioms cs_inverse
#print axioms cs_cancel
#print axioms cs_live_nonzero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

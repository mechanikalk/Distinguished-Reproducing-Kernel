import ReturnSignedRing
import ReturnSignedLive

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

/-- Equality of closed comparison states is stable. -/
theorem sd_stable (h : rf_law Q e o) (s : Start Q e f o) (u : mc_state Q e f U) (v : mc_state Q e f V)
    (nn : ¬ ¬ sd_eq U V) : sd_eq U V := by
  intro x
  exact ⟨fun ux => pm_member_stable h s v (mc_fixed u ux)
    (fun no => nn (fun eq => no ((eq x).mp ux))),
    fun vx => pm_member_stable h s u (mc_fixed v vx)
      (fun no => nn (fun eq => no ((eq x).mpr vx)))⟩

/-- A negative test of membership gives a bound, without deciding a sign. -/
theorem sd_nonpos (h : rf_law Q e o) (s : Start Q e f o) (u : mc_state Q e f U) (miss : ¬ U o) :
    mc_pos Q e f o (mc_neg Q e f o U) := by
  have fo := adjoint_zero s.1.spine
  have top := pm_reverse_sub h s (mc_principal s fo) u
    (fun i => miss (i o (norm_refl s.1.spine fo.1)))
  exact ⟨mc_neg_state s u,o,⟨fo,top⟩,
    (Seed.moves s.1.spine.incidence s.1.spine.moves).plus_zero fo.1 s.1.spine.origin⟩

theorem sd_square (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) : mc_pos Q e f o (sd_mul Q e f o U U) := by
  have b := sd_product h s nh u u
  refine ⟨b,pm_member_stable h s b (adjoint_zero s.1.spine) ?_⟩
  intro no
  have miss : ¬ U o := fun yes => no ((sd_positive h s nh ⟨u,yes⟩ ⟨u,yes⟩ o).mpr
    (pm_pos s ⟨u,yes⟩ ⟨u,yes⟩).2)
  have r := sd_nonpos h s u miss
  exact no ((sd_neg_pair h s nh u u o).mp
    ((sd_positive h s nh r r o).mpr (pm_pos s r r).2))

theorem sd_reduce_pos (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_pos Q e f o U) (zero : sd_eq (sd_mul Q e f o U U) (mc_point Q e f o)) : sd_eq U (mc_point Q e f o) := by
  apply (pm_zero_iff h s u).mpr
  intro live
  obtain ⟨V,v,_,uv⟩ := sd_live_inverse h s nh u live
  have sq := sd_trans (sd_symm (sd_positive h s nh u u)) zero
  have eq : sd_eq U (mc_point Q e f o) := fun x => (pm_undo (x:=x) h s u u v uv).symm.trans
    ((pm_congr (fun _ => Iff.rfl) sq x).trans (pm_zero_mul s v))
  exact (pm_zero_iff h s u).mp eq live

theorem sd_reduced (h : rf_law Q e o) (s : Start Q e f o) (nh : hr_unbounded Q e f) (u : mc_state Q e f U) : sd_eq (sd_mul Q e f o U U) (mc_point Q e f o) ↔ sd_eq U (mc_point Q e f o) := by
  have z := (pm_zero_pos s).1
  constructor
  · intro zero
    apply sd_stable h s u z
    intro bad
    have m := sd_nonpos h s u (fun yes => bad (sd_reduce_pos h s nh ⟨u,yes⟩ zero))
    have eq := sd_reduce_pos h s nh m (sd_trans (sd_neg_pair h s nh u u) zero)
    exact bad (sd_trans (fun _ => (mc_sum_zero s u).symm)
      (sd_trans (sd_add sd_refl (sd_symm eq)) (fun _ => sd_inv h s nh u)))
  intro eq
  exact sd_trans (sd_congr h s nh u u sd_refl eq) (sd_zero_map h s nh (sd_left h s nh u))

#print axioms sd_stable
#print axioms sd_nonpos
#print axioms sd_square
#print axioms sd_reduce_pos
#print axioms sd_reduced
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

import ThermalRetentionGrowth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Replacing the count by another name for the same row leaves
    the collection itself unchanged. -/
theorem thermal_retention_move (w : rw_marked Q e o f M D P) {U' V' : X → Prop}
    (run : RetentionAfter Q e o K L U' n V') :
    ∀ m, SameRow Q n m → RetentionAfter Q e o K L U' m V' := by
  refine run (fun i Y' => ∀ m, SameRow Q i m → RetentionAfter Q e o K L U' m Y') ?_ ?_
  · exact fun i iz m im _ start _ => start m (am_trans (am_rev im) iz)
  intro i j W' earlier ij m jm F start next
  exact next i m W' (earlier i am_refl F start next) ((ag_rows w am_refl am_refl jm).mp ij)

/-- A later sequence really is a continuation of the same evaluations. -/
theorem thermal_retention_add (w : rw_marked Q e o f M D P) {U' V' W' : X → Prop}
    (first : RetentionAfter Q e o K L U' n V')
    (next : RetentionAfter Q e o K L V' j W') :
    ∀ m, IntrinsicSum Q n j m → RetentionAfter Q e o K L U' m W' := by
  refine next (fun i Y' => ∀ m, IntrinsicSum Q n i m → RetentionAfter Q e o K L U' m Y') ?_ ?_
  · exact fun i iz m ni => thermal_retention_move w first m ((rc_add_zero w iz).mp ni)
  intro i j W' earlier ij m nj F start step
  obtain ⟨p,ni⟩ := (an_group w).reversible.toProbeSum.total n i
  exact step p m W' (earlier p ni F start step) ((rc_add_step w ij ni).mp nj)

/-- Existence of the count peak reached from the blank, and the
    gain needed to test the remaining distance to the half ratio. -/
theorem thermal_retention_radius (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (cn : rc_count Q e o n) (nz : ¬ SameRow Q n o) :
    ∃ V' x m, RetentionAfter Q e o K L (SameRow Q o) n V' ∧
      RadiusPeak Q e o V' x m ∧ rc_count Q e o m ∧ ¬ SameRow Q m o ∧ RadialLe Q e o n m := by
  have initial : RadiusPeak Q e o (SameRow Q o) o o := by
    refine ⟨am_refl,ap_zero w o,?_⟩
    intro y t oy yy
    exact thermal_le_same w (ap_unique w yy (ap_compat w (ap_zero w o) oy oy am_refl))
  obtain ⟨V',run⟩ := thermal_retention_exists K L (SameRow Q o) cn
  obtain ⟨_,x,m,a,peak,oa,le,count,more⟩ := thermal_retention_growth w k' l' initial run
  have na := (rc_add_zero w am_refl).mp (an_swap w oa)
  exact ⟨V',x,m,run,peak,count (rc_null am_refl),((ro_pos_iff w).mpr (more nz).1).2,
    thermal_le_trans w (thermal_le_same w na) le⟩

#print axioms thermal_retention_move
#print axioms thermal_retention_add
#print axioms thermal_retention_radius
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

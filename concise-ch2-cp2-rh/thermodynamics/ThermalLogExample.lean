import ThermalEntropyCold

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

/-- The origin gives a zero-width measurement. -/
theorem thermal_entropy_origin (w : rw_marked Q e o f M D P) : EntropyBand Q e o o e o o := by
  have zo : IntrinsicSum Q o o o := (rc_add_zero w am_refl).mpr am_refl
  have eo : IntrinsicSum Q e o e := (rc_add_zero w am_refl).mpr am_refl
  have cell : RadialCell Q e o e o o :=
    (thermal_cell_iff w).mpr ⟨eo,ro_zero,e,am_one_left,an_swap w eo⟩
  exact ⟨o,o,thermal_band_point w cell,zo,zo⟩

/-- A concrete nonzero pair at a=3 and b=1. -/
theorem thermal_log_example (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k) :
    ∃ T x W p q A G N, am_mul Q e o s T e ∧
      ModeGeometry Q e o K L r s T x W p q A G N ∧ ro_positive Q e o A ∧
      ∀ m, rc_count Q e o m →
        ∃ l u d v, EntropyBand Q e o A N l u ∧ IntrinsicSum Q l d u ∧
          am_mul Q e o m d v ∧ ro_less Q e o v e := by
  have cs := rc_succ (rc_succ (count_one w) two) three
  obtain ⟨T,x,W,p,q,A,G,N,_,te,geo,pos,_,_,_,_,all⟩ :=
    thermal_log_modes w k' l' two three five cs (count_one w) (ro_unit w).2 two (roc_next w three)
  exact ⟨T,x,W,p,q,A,G,N,te,geo,pos,fun m cm => (all m cm).2.1⟩

#print axioms thermal_entropy_origin
#print axioms thermal_log_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

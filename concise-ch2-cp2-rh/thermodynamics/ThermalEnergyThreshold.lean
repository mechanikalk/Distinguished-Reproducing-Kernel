import ThermalEnergyStage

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

/-- At a fixed tolerance, one successful energy reading, success at
    every sufficiently late observation and detection of the tolerance
    by a recovered count are equivalent. This includes tolerance zero. -/
theorem thermal_energy_threshold (w : rw_marked Q e o f M D P)
    (existsAt : ∀ i, rc_count Q e o i → ¬ SameRow Q i o → ∃ C, ContactEnergyAt Q e o K L r s k i C)
    (data : ∀ i C, ContactEnergyAt Q e o K L r s k i C →
      rc_count Q e o i ∧ (¬ SameRow Q i o) ∧ ro_positive Q e o C ∧
      ∃ m p d, rc_count Q e o m ∧ RadialLe Q e o i m ∧ am_mul Q e o m p e ∧
        ro_less Q e o C p ∧ IntrinsicSum Q C C d ∧ ro_less Q e o p d)
    (sq : ro_real_square Q e o q) :
    let energy := ContactEnergyAt Q e o K L r s k
    let hit := ∃ n b, rc_count Q e o n ∧ am_mul Q e o n q b ∧ ro_less Q e o e b
    (hit ↔ ∃ i C, energy i C ∧ ro_less Q e o C q) ∧
    (hit ↔ ∃ n, rc_count Q e o n ∧ (¬ SameRow Q n o) ∧
      ∀ i, rc_count Q e o i → RadialLe Q e o n i →
        ∀ C, energy i C → ro_less Q e o C q) := by
  intro energy hit
  let later := ∃ n, rc_count Q e o n ∧ (¬ SameRow Q n o) ∧
    ∀ i, rc_count Q e o i → RadialLe Q e o n i → ∀ C, energy i C → ro_less Q e o C q
  have allLater : hit → later := by
    rintro ⟨n,b,cn,nq,eb⟩
    have live : ¬ SameRow Q n o := fun no =>
      ro_strict w (ro_trans w ((ro_pos_iff w).mp (ro_unit w)) eb)
        (am_rev ((am_zero w nq).mpr (.inl no)))
    refine ⟨n,cn,live,?_⟩
    intro i _ ni C read
    obtain ⟨_,_,_,m,p,_,cm,im,mp,cp,_⟩ := data i C read
    have pm : ro_positive Q e o m :=
      ⟨roc_nonnegative w cm,fun mo => am_one_live w ((am_zero w mp).mpr (.inl mo))⟩
    obtain ⟨u,mq,_⟩ := am_total w (ad_axis w mp) q
    have aq := am_star_axis w (ro_self w sq)
    have bu := thermal_le_scale w sq (thermal_le_trans w ni im)
      (aq_comm w nq aq) (aq_comm w mq aq)
    exact ro_trans w cp ((ro_dilate w pm mp mq).mpr (thermal_strict_weak w eb bu))
  have one : later → ∃ i C, energy i C ∧ ro_less Q e o C q := by
    rintro ⟨n,cn,nz,all⟩
    obtain ⟨C,read⟩ := existsAt n cn nz
    exact ⟨n,C,read,all n cn (thermal_le_same w am_refl) C read⟩
  have back : (∃ i C, energy i C ∧ ro_less Q e o C q) → hit := by
    rintro ⟨i,C,read,cq⟩
    obtain ⟨_,_,_,m,p,d,cm,_,mp,_,cc,pd⟩ := data i C read
    have pm : ro_positive Q e o m :=
      ⟨roc_nonnegative w cm,fun mo => am_one_live w ((am_zero w mp).mpr (.inl mo))⟩
    obtain ⟨t,qq⟩ := (an_group w).reversible.toProbeSum.total q q
    obtain ⟨n,mm⟩ := (an_group w).reversible.toProbeSum.total m m
    have cn := count_add w cm cm mm
    obtain ⟨a,mq,_⟩ := am_total w (ad_axis w mp) q
    obtain ⟨b,mt,_⟩ := am_total w (ad_axis w mp) t
    obtain ⟨_,nq,_⟩ := am_total w (am_star_axis w (rc_self w cn)) q
    have eq := (an_group w).single (ad_right w (an_group w) mm mq mq nq)
      (ag_distrib w qq mq mq mt)
    exact ⟨n,b,cn,am_move w nq am_refl am_refl eq,(ro_dilate w pm mp mt).mp
      (ro_trans w pd (thermal_add_lt w cq cq cc qq))⟩
  exact ⟨⟨fun h => one (allLater h),back⟩,⟨allLater,fun h => back (one h)⟩⟩

#print axioms thermal_energy_threshold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

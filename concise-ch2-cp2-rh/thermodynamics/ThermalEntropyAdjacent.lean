import ThermalObservationOrder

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

/-- Between strictly ordered recovered counts there is room for
    at least one unit. This is an internal discreteness argument. -/
theorem thermal_count_room (w : rw_marked Q e o f M D P)
    (ci : rc_count Q e o i) (cj : rc_count Q e o j)
    (ij : ro_less Q e o i j) (ib : IntrinsicSum Q i e b) : RadialLe Q e o b j := by
  obtain ⟨g,cg,ng,ig⟩ := (roc_gap w ci cj).mp ij
  obtain ⟨d,cd,de⟩ := (rc_cases cg).resolve_left ng
  exact ⟨d,roc_nonnegative w cd,thermal_regroup w ib (an_swap w de) ig⟩

/-- The same successor can be recognized from direct entropy
    intervals alone. A skipped observation provides an actual
    intervening interval, even for independently supplied endpoints. -/
theorem thermal_entropy_adjacent (w : rw_marked Q e o f M D P)
    (ee : Q e e) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    {E' H' : X → Prop} {T' S' A' N' U' V' l' h' : X}
    (first : RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h)
    (other : RetainedObservation Q e o K L r s k j H' y v n q T' S' A' N' U' V' l' h') :
    IntrinsicSum Q i e j ↔ ro_less Q e o h l' ∧
      ∀ b W' x₁ z₁ m₁ p₁ T₁ S₁ A₁ N₁ U₁ V₁ l₁ h₁,
        RetainedObservation Q e o K L r s k b W' x₁ z₁ m₁ p₁ T₁ S₁ A₁ N₁ U₁ V₁ l₁ h₁ →
        ¬ (ro_less Q e o h l₁ ∧ ro_less Q e o h₁ l') := by
  have ci := thermal_retention_count first.1
  have cj := thermal_retention_count other.1
  have gap := (thermal_observation_order w ee kc lp two three five four nine first other).2.2.1
  constructor
  · intro ij
    refine ⟨gap.mp (roc_next w ij),?_⟩
    intro b W' x₁ z₁ m₁ p₁ T₁ S₁ A₁ N₁ U₁ V₁ l₁ h₁ middle between
    have ib := (thermal_observation_order w ee kc lp two three five four nine
      first middle).2.2.1.mpr between.1
    have bj := (thermal_observation_order w ee kc lp two three five four nine
      middle other).2.2.1.mpr between.2
    have jb := thermal_count_room w ci (thermal_retention_count middle.1) ib ij
    exact ro_strict w (thermal_le_lt w jb bj) am_refl
  rintro ⟨lt,none⟩
  obtain ⟨b,ib⟩ := (an_group w).reversible.toProbeSum.total i e
  have cb := rc_succ ci ib
  obtain ⟨d,nd,bd⟩ := thermal_count_room w ci cj (gap.mpr lt) ib
  have zero : SameRow Q d o := by
    refine thermal_gap_vanishes w bd nd ?_ am_refl
    rcases ro_total w (ro_self w (roc_nonnegative w cj)) (ro_self w (roc_nonnegative w cb)) with eq|jb|bj
    · exact thermal_le_same w eq
    · exact thermal_weak jb
    obtain ⟨W',x₁,z₁,m₁,p₁,T₁,S₁,A₁,N₁,U₁,V₁,l₁,h₁,middle⟩ :=
      thermal_observation_exists w ee kc lp two three five cb (roc_live w ci ib)
    have left := (thermal_observation_order w ee kc lp two three five four nine
      first middle).2.2.1.mp (roc_next w ib)
    have right := (thermal_observation_order w ee kc lp two three five four nine
      middle other).2.2.1.mp bj
    exact (none b W' x₁ z₁ m₁ p₁ T₁ S₁ A₁ N₁ U₁ V₁ l₁ h₁ middle ⟨left,right⟩).elim
  exact (ag_rows w am_refl am_refl ((rc_add_zero w zero).mp bd)).mp ib

#print axioms thermal_count_room
#print axioms thermal_entropy_adjacent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

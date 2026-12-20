import ThermalBalance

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

/-- The two readings straddle the amplitude on their common boundary.
    A single density with their total moves a strictly positive mass from
    the first interval to the second. It cannot itself straddle any value. -/
theorem thermal_pooled_masses (w : rw_marked Q e o f M D P)
    (pu : ro_positive Q e o u) (pv : ro_positive Q e o v)
    (pa : ro_positive Q e o a) (pb : ro_positive Q e o b)
    (pp : ro_positive Q e o p) (up : am_mul Q e o u p i) (vp : am_mul Q e o v p j)
    (ia : ro_less Q e o i a) (bj : ro_less Q e o b j) :
    ∃ W T F A B, IntrinsicSum Q u v W ∧ IntrinsicSum Q a b T ∧
      ro_positive Q e o F ∧ am_mul Q e o W F T ∧
      (∀ g, am_mul Q e o W g T ↔ SameRow Q g F) ∧
      am_mul Q e o u F A ∧ am_mul Q e o v F B ∧ IntrinsicSum Q A B T ∧
      ro_positive Q e o A ∧ ro_positive Q e o B ∧
      ro_less Q e o A a ∧ ro_less Q e o b B ∧
      ∀ t l h, am_mul Q e o u t l → am_mul Q e o v t h →
        ¬ (ro_less Q e o l A ∧ ro_less Q e o B h) := by
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨W,uv⟩ := total u v
  obtain ⟨T,ab⟩ := total a b
  obtain ⟨F,pF,wf,only⟩ := thermal_divide w (ro_rise w pu.1 pv uv) (ro_rise w pa.1 pb ab)
  obtain ⟨A,uf,_⟩ := am_total w (ad_axis w up) F
  obtain ⟨B,vf,_⟩ := am_total w (ad_axis w vp) F
  have AB := ad_right w (an_group w) uv uf vf wf
  have shift : ro_less Q e o A a ↔ ro_less Q e o b B := by
    constructor
    · rintro ⟨d,pd,ad⟩
      exact ⟨d,pd,az_difference w ab AB ad⟩
    rintro ⟨d,pd,bd⟩
    exact ⟨d,pd,az_difference w (an_swap w AB) (an_swap w ab) bd⟩
  have lower : ro_less Q e o A a := by
    rcases ro_total w (ro_self w pF.1) (ro_self w pp.1) with eq | lt | gt
    · exact ro_lt_rows w ia (am_congr w up uf am_refl (am_rev eq)) am_refl
    · exact ro_trans w ((ro_dilate w pu uf up).mp lt) ia
    exact shift.mpr (ro_trans w bj ((ro_dilate w pv vp vf).mp gt))
  refine ⟨W,T,F,A,B,uv,ab,pF,wf,only,uf,vf,AB,ro_times w pu pF uf,
    ro_times w pv pF vf,lower,shift.mp lower,?_⟩
  intro t l h ut vt both
  exact ro_reverse w ((ro_dilate w pu ut uf).mpr both.1) ((ro_dilate w pv vf vt).mpr both.2)

#print axioms thermal_pooled_masses
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

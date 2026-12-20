import ThermalContactEnergyAt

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

/-- Both energy inequalities refer to the same observation. Recover
    the positive count from the existence of the contact. -/
theorem thermal_energy_stage (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (eu : IntrinsicSum Q e u o) (sg : am_mul Q e o s G₁ u) (rw : am_mul Q e o r G₂ u)
    (reading : ContactEnergyAt Q e o K L r s k i C) :
    rc_count Q e o i ∧ (¬ SameRow Q i o) ∧ ro_positive Q e o C ∧
    ∃ m p d, rc_count Q e o m ∧ RadialLe Q e o i m ∧ am_mul Q e o m p e ∧
      ro_less Q e o C p ∧ IntrinsicSum Q C C d ∧ ro_less Q e o p d := by
  have prev := reading
  obtain ⟨E',x,z,m,p,T,S,A,N,U,V,l,h,_,_,_,_,_,_,_,_,one,_⟩ := prev
  have ci := thermal_retention_count one.1
  have ni : ¬ SameRow Q i o := by
    rcases thermal_retention_cases one.1 with base|⟨_,_,earlier,add,_⟩
    · obtain ⟨y,hy,yz⟩ := one.2.2.1.1
      exact False.elim ((am_is_zero w).mpr (am_rev ((base.2 y).mpr hy)) z yz)
    exact (ro_rise w (roc_nonnegative w (thermal_retention_count earlier)) (ro_unit w) add).2
  obtain ⟨cm,im,mp,_,_,_,_,C',_,d,_,_,_,_,_,_,_,_,_,_,_,_,_,inner,_,_,pc,lt,_,_,_,_,_,
    rc,_,_,_,half,_⟩ := thermal_observation_energy w ee kc lp two three five eu sg rw ni one
  obtain ⟨y,b,c,a,F,H,R,I,geo,cp,yb,si⟩ := inner
  have new : ContactEnergyAt Q e o K L r s k i C' :=
    ⟨E',x,z,m,p,T,S,A,N,U,V,l,h,y,b,c,a,F,H,R,I,one,geo,cp,yb,si⟩
  have same := thermal_contact_energy_same w ee kc lp two three new reading am_refl
  exact ⟨ci,ni,ro_pos_transfer w pc same,m,p,d,cm,im,mp,ro_lt_rows w lt same am_refl,
    (ag_rows w same same am_refl).mp ((ri_double w two).mp rc),half⟩

#print axioms thermal_energy_stage
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

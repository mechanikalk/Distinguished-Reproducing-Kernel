import ThermalObservationEnergy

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

/-- Read the contact side of an observation. Add the form diagonals
    on that side and multiply by its own observed ratio. -/
def ContactEnergyAt (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (r s k i C : X) : Prop :=
  ∃ E' x z m p T S A N U V l h y b c d F H R I,
    RetainedObservation Q e o K L r s k i E' x z m p T S A N U V l h ∧
    ModeGeometry Q e o K L r s S y b c d F H R ∧ SameRow Q c p ∧
    IntrinsicSum Q y b I ∧ am_mul Q e o S I C

theorem thermal_contact_energy_exists (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (ci : rc_count Q e o i) (ni : ¬ SameRow Q i o) :
    ∃ C, ContactEnergyAt Q e o K L r s k i C := by
  obtain ⟨E',x,z,m,p,T,S,A,N,U,V,l,h,one⟩ :=
    thermal_observation_exists w ee kc lp two three five ci ni
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,y,b,c,d,F,H,R,_,I,_,_,_,C,
    _,_,inner,cp,_,_,_,_,_,_,_,yb,_,_,_,_,si,_⟩ := one.2.2.2.1
  exact ⟨C,E',x,z,m,p,T,S,A,N,U,V,l,h,y,b,c,d,F,H,R,I,one,inner,cp,yb,si⟩

/-- A common stage fixes the same nearest contact radius. This
    determines both form diagonals and the raw contact energy. -/
theorem thermal_contact_energy_same (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (first : ContactEnergyAt Q e o K L r s k i C)
    (other : ContactEnergyAt Q e o K L r s k j B) (ij : SameRow Q i j) :
    SameRow Q C B := by
  obtain ⟨E',_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,one,inner,cp,yb,si⟩ := first
  obtain ⟨H',_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,last,more,cp',yb',si'⟩ := other
  obtain ⟨_,nm,_,_,_,mp⟩ := thermal_observed_extrema w ee kc lp one.1 one.2.1 one.2.2.1
  obtain ⟨_,_,_,_,_,nq⟩ := thermal_observed_extrema w ee kc lp last.1 last.2.1 last.2.2.1
  have mn := thermal_peak_agreement w (thermal_retention_unique w one.1 j H' last.1 ij)
    one.2.1 last.2.1
  have pq := (am_cancel w nm mp (am_move w nq (am_rev mn) am_refl am_refl)).mpr am_refl
  have ss := (thermal_mode_radius_order w two inner more).2.1.mp
    (am_trans cp (am_trans pq (am_rev cp')))
  obtain ⟨cc,dd⟩ := thermal_second_same w two three inner more ss
  obtain ⟨ey,eb,_⟩ := thermal_geometry_read w inner
  obtain ⟨ey',eb',_⟩ := thermal_geometry_read w more
  have yy := (an_group w).single ((ag_rows w am_refl cc am_refl).mp ey) ey'
  have bb := (an_group w).single ((ag_rows w am_refl dd am_refl).mp eb) eb'
  exact am_congr w si si' ss ((an_group w).single ((ag_rows w yy bb am_refl).mp yb) yb')

#print axioms ContactEnergyAt
#print axioms thermal_contact_energy_exists
#print axioms thermal_contact_energy_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

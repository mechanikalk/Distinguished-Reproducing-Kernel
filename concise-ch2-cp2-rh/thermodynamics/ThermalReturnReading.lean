import ThermalReturnContact
import ThermalScalarModes
import ThermalSpreadReport

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Evaluate a compact diagonal and take a nearest contact of
    that row. Fit the measured modes at the two squared radii,
    read both raw energies, and weight by the first spreads.
    No collection, stage, extremal scale or energy test enters. -/
def DiagonalEnergy (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (r s x m p T S E : X) : Prop :=
  ∃ d z D C u v, K x x d ∧ ap_value Q e o d d m ∧
    NearestContact Q e o (SameRow Q d) z p ∧
    (∃ y b j A G N I, ModeGeometry Q e o K L r s T y b m j A G N ∧
      IntrinsicSum Q y b I ∧ am_mul Q e o T I D) ∧
    (∃ y b j A G N I, ModeGeometry Q e o K L r s S y b p j A G N ∧
      IntrinsicSum Q y b I ∧ am_mul Q e o S I C) ∧
    IntrinsicSum Q S S u ∧ IntrinsicSum Q T T v ∧ SpreadMix Q e o u v D C E

/-- A diagonal reading exists at every input. Both modes are
    constructed from positive scalar radii, regardless of whether
    either radius can be written as a count. -/
theorem thermal_return_reading (w : rw_marked Q e o f M D₀ P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (x : X) : ∃ m p T S E, DiagonalEnergy Q e o K L r s x m p T S E := by
  obtain ⟨_,xx,_⟩ := ap_total w x x
  obtain ⟨d,m,z,p,xd,dd,em,_,near,_,_,mp⟩ := thermal_return_contact w ee kc lp xx
  have pm := (ro_pos_iff w).mpr (thermal_strict_weak w ((ro_pos_iff w).mp (ro_unit w)) em)
  obtain ⟨T,y,b,j,A,G,N,pt,out⟩ := thermal_scalar_modes w kc lp two three pm
  obtain ⟨S,y',b',j',A',G',N',ps,cold⟩ :=
    thermal_scalar_modes w kc lp two three (inverse_positive w pm mp)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨I,yb⟩ := plus y b
  obtain ⟨I',yb'⟩ := plus y' b'
  obtain ⟨D,ti,_⟩ := am_total w (am_star_axis w (ro_self w pt.1)) I
  obtain ⟨C,si,_⟩ := am_total w (am_star_axis w (ro_self w ps.1)) I'
  obtain ⟨u,ss⟩ := plus S S
  obtain ⟨v,tt⟩ := plus T T
  obtain ⟨a,ud,_⟩ := am_total w (am_star_axis w (ro_self w (ro_add w ps.1 ps.1 ss))) D
  obtain ⟨b'',vc,_⟩ := am_total w (am_star_axis w (ro_self w (ro_add w pt.1 pt.1 tt))) C
  obtain ⟨E,ab⟩ := plus a b''
  exact ⟨m,p,T,S,E,d,z,D,C,u,v,xd,dd,near,⟨y,b,j,A,G,N,I,out,yb,ti⟩,
    ⟨y',b',j',A',G',N',I',cold,yb',si⟩,ss,tt,a,b'',ud,vc,ab⟩

theorem thermal_return_positive (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (geo : ModeGeometry Q e o K L r s T x W m j A G N)
    (pm : ro_positive Q e o m) : ro_positive Q e o T := by
  obtain ⟨_,_,_,_,_,_,_,pt,sample⟩ := thermal_scalar_modes w kc lp two three pm
  exact ro_pos_transfer w pt ((thermal_mode_radius_order w two sample geo).2.1.mp am_refl)

#print axioms DiagonalEnergy
#print axioms thermal_return_reading
#print axioms thermal_return_positive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

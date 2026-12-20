import ThermalColdControl
import ThermalRetainedContact
import ThermalContactFit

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

/-- Look for the largest fitting temperature at the nearest contact.
    No positivity, saturation of the radius, entropy bound, or
    trajectory beyond this observation is required. -/
def ContactModes (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (r s n T p A N : X) : Prop :=
  ∃ V' z x W i j G, RetentionAfter Q e o K L (SameRow Q o) n V' ∧
    NearestContact Q e o V' z p ∧ PeakRatio Q e o K L r s p T ∧
    ModeGeometry Q e o K L r s T x W i j A G N

theorem thermal_cold_reading (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (cn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    ∃ T p A N, ContactModes Q e o K L r s n T p A N := by
  obtain ⟨V',run⟩ := thermal_retention_exists K L (SameRow Q o) cn
  obtain ⟨_,_,_,z,p,cm,nm,_,_,_,_,_,_,_,_,_,mp,_,_,_,near,_⟩ :=
    thermal_retained_contact w ee kc lp nn run
  obtain ⟨_,_,_,T,_,_,x,W,i,j,A,G,N,_,_,_,_,_,_,_,_,_,best,_,_,_,_,_,_,_,geo,_⟩ :=
    thermal_contact_fit w kc lp two three five cm nm mp
  exact ⟨T,p,A,N,V',z,x,W,i,j,G,run,near,best,geo⟩

/-- At each positive observation every maximal fitting measurement has
    positive temperature. Every entropy interval has upper endpoint
    above the contact radius, and one direct band lies below four
    times that radius. -/
theorem thermal_cold_read (w : rw_marked Q e o f M D P) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (four : am_mul Q e o r r c) (nn : ¬ SameRow Q n o)
    (obs : ContactModes Q e o K L r s n T p A N) :
    ro_positive Q e o T ∧ ro_less Q e o T p ∧
    (∀ i j, EntropyBand Q e o A N i j → ro_less Q e o p j) ∧
    ∃ m l u v, rc_count Q e o m ∧ RadialLe Q e o n m ∧ am_mul Q e o m p e ∧
      EntropyBand Q e o A N l u ∧ IntrinsicSum Q A A u ∧
      ro_less Q e o p l ∧ RadialLe Q e o l u ∧ ro_less Q e o u v ∧ am_mul Q e o c p v := by
  obtain ⟨_,_,_,_,_,_,_,run,near,top,geo⟩ := obs
  obtain ⟨_,_,m,_,_,cm,nm,le,_,_,_,_,_,_,_,_,mp,_,_,_,_,only,_⟩ :=
    thermal_retained_contact w ee kc lp nn run
  have hit := am_move w mp am_refl (am_rev (only _ _ near).2) am_refl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,best,_,ps,_,_,_,_,_,other,ip,_⟩ :=
    thermal_contact_fit w kc lp two three five cm nm hit
  have ts := thermal_peak_ratio_unique w best top
  have tp := ro_pos_transfer w ps (am_rev ts)
  have eq := am_trans ((thermal_mode_radius_order w two geo other).2.1.mpr ts) ip
  obtain ⟨l,u,band,aa,il,lu,compare⟩ := thermal_cold_interval w two three geo tp
  obtain ⟨v,ci,uv,ti⟩ := thermal_cold_scale w two three four geo tp aa
  exact ⟨tp,ro_lt_rows w ti am_refl eq,fun i j test => ro_lt_rows w (compare i j test).2 eq am_refl,
    m,l,u,v,cm,le,hit,band,aa,ro_lt_rows w il eq am_refl,lu,uv,am_move w ci am_refl eq am_refl⟩

#print axioms ContactModes
#print axioms thermal_cold_reading
#print axioms thermal_cold_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

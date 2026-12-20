import ThermalCutFinite
import ThermalPartitionProduct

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

/-- Both shell channels and the two modal radii are recovered on the
    very same tables. The product of the squared radii is six times
    the uniquely measured least upper value of emitted differences. -/
theorem thermal_partition_sample (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (five : IntrinsicSum Q r s k) (six : am_mul Q e o s r g)
    (eu : IntrinsicSum Q e u o) (sg : am_mul Q e o s G₁ u) (rw : am_mul Q e o r G₂ u)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bn : IntrinsicSum Q b b n) (low : ro_less Q e o n a) :
    ∃ T Z₁ x W p q A G N, am_mul Q e o a T b ∧ ro_positive Q e o T ∧
      ShellTotal Q e o K L a b G₁ G₂ Z₁ ∧ ro_positive Q e o Z₁ ∧
      (∀ l, ShellTotal Q e o K L a b G₁ G₂ l ↔ SameRow Q l Z₁) ∧
      ModeGeometry Q e o K L r s T x W p q A G N ∧
      ro_positive Q e o p ∧ ro_positive Q e o q ∧ am_mul Q e o g Z₁ G := by
  obtain ⟨_,_,Z₁,read,pz,only⟩ := thermal_cut_finite w kc lp ca cb nb bn low two three eu sg rw
  obtain ⟨T,_,_,_,x,W,p,q,A,G,_,N,_,_,_,_,_,_,atb,pt,_,_,geo,_,_,_,_,_,_,_,pp,pq,_⟩ :=
    thermal_mode_record w kc lp two three five ca cb nb bn low
  have scale := (thermal_mass_radii w kc lp two three five six ca cb nb bn low atb geo read).2.2
  exact ⟨T,Z₁,x,W,p,q,A,G,N,atb,pt,(only _).mpr am_refl,pz,only,geo,pp,pq,scale⟩

#print axioms thermal_partition_sample
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

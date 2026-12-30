import ThermalCutTransfer
import ThermalChannelRecover
import ThermalMixedStep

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

/-- At equality use the second channel. Beyond equality use
    the first. Both comparisons use one and the same product. -/
theorem thermal_cut_other (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    {T : X → X → X → X → Prop}
    (nb : ¬ SameRow Q b o) (bn : IntrinsicSum Q b b n)
    (hot : SameRow Q a n ∨ ro_less Q e o a n)
    (cover : ChannelCoverage Q e o K L a b T)
    (law : ChannelComposition Q e o K L a b T)
    (nx : ¬ SameRow Q x o) (step : WeightedStep Q e o K L a b x y q R S V)
    (pair : T R S I F) (af : IntrinsicSum Q A F I)
    (pa : ro_positive Q e o A) (pf : ro_positive Q e o F)
    (nz : ¬ SameRow Q z o) (other : WeightedStep Q e o K L a b z p v r s t)
    (hit : T r s i g) : ro_positive Q e o i ∨ ro_positive Q e o g := by
  have first : MeasuredChannels Q e o K L a b R S := ⟨x,y,q,V,step⟩
  have second : MeasuredChannels Q e o K L a b r s := ⟨z,p,v,t,other⟩
  obtain ⟨_,_,_,x',y',q',U,W,B,_,_,_,_,_,_,_,prod,rr,ss,_⟩ :=
    thermal_mixed_step w k' l' step other
  have both : MeasuredChannels Q e o K L a b U W := ⟨x',y',q',B,prod⟩
  obtain ⟨J,h,last⟩ := cover U W both
  obtain ⟨ar,as'⟩ := thermal_channel_axis w second
  obtain ⟨j,l,rj,sl,ij,fl⟩ :=
    law R S r s U W first second both rr ss I F i g J h pair hit last
  obtain ⟨k,m,rk,sm,ik,fm⟩ := law r s R S U W second first both
    (aq_comm w rr ar) (aq_comm w ss as') i g I F J h hit pair last
  obtain ⟨_,sr,eq,gt⟩ := thermal_cut_factors w k' l' nb bn nx step
  obtain ⟨_,sr',eq',gt'⟩ := thermal_cut_factors w k' l' nb bn nz other
  rcases hot with an|an
  · exact .inr (thermal_cut_transfer w pf (.inr
      ⟨ro_lt_rows w sr am_refl (eq.mpr an),ro_lt_rows w sr' am_refl (eq'.mpr an)⟩) sl sm fl fm)
  exact .inl (thermal_cut_transfer w (ro_rise w pa.1 pf af)
    (.inl ⟨gt.mpr an,gt'.mpr an⟩) rj rk ij ik)

#print axioms thermal_cut_other
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

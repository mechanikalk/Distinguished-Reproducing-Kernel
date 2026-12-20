import ThermalObservationTotals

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

/-- Put each entropy change on its measured partition quotient,
    keeping the temperature step used by the other channel. -/
theorem thermal_channel_gain (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (six : ro_positive Q e o g)
    (pt : ro_positive Q e o T) (ps : ro_positive Q e o S)
    (ph : ro_positive Q e o h) (sh : IntrinsicSum Q S h T)
    (first : ∃ y b c d B H R I, ModeGeometry Q e o K L r s T y b c d B H R ∧
        IntrinsicSum Q r B I ∧ am_mul Q e o T I U ∧ am_mul Q e o g Z₁ H)
    (other : ∃ y b c d B H R I, ModeGeometry Q e o K L r s S y b c d B H R ∧
        IntrinsicSum Q r B I ∧ am_mul Q e o S I V ∧ am_mul Q e o g Z₂ H) :
    ∃ J C Y d l t, IntrinsicSum Q V J U ∧ ro_positive Q e o J ∧
      ro_positive Q e o C ∧ am_mul Q e o h C J ∧ am_mul Q e o Y Z₂ Z₁ ∧
      EntropyBand Q e o d Y l t ∧ am_mul Q e o T l J ∧ am_mul Q e o S t J := by
  obtain ⟨_,_,_,_,_,_,_,_,hot,re,te,gz⟩ := first
  obtain ⟨_,_,_,_,_,_,_,_,cold,ri,si,gy⟩ := other
  obtain ⟨pq,qp,_⟩ := thermal_outer_mode w two three hot pt
  obtain ⟨gap,pg,sum⟩ := qp
  obtain ⟨_,d,_,_,_,Y,_,_,_,_,J,_,_,l,t,_,_,_,_,_,_,_,C,_,
    sh',_,_,_,_,_,_,_,_,ratio,re',ri',te',si',vj,pj,_,_,_,band,tl,st,
    _,_,_,_,_,_,_,_,_,_,_,_,_,pc,prod,_⟩ :=
    thermal_partition_joint w kc lp two three six hot cold pt ps
      (ro_rise w pq.1 pg sum) pq gz gy ⟨h,ph,sh⟩
  have eq := (an_group w).cancel sh' sh am_refl
  have top := am_congr w te' te am_refl ((an_group w).single re' re)
  have bot := am_congr w si' si am_refl ((an_group w).single ri' ri)
  exact ⟨J,C,Y,d,l,t,(ag_rows w bot am_refl top).mp vj,pj,pc,
    am_move w prod eq am_refl am_refl,ratio,band,tl,st⟩

/-- Express net growth as the difference of the two changes.
    The same positive step orders the two heat capacities. -/
theorem thermal_channel_balance (w : rw_marked Q e o f M D P)
    (first : IntrinsicSum Q a b V) (last : IntrinsicSum Q c d W)
    (up : IntrinsicSum Q a J c) (down : IntrinsicSum Q d R b)
    (rise : ro_less Q e o V W) (ph : ro_positive Q e o h)
    (hc : am_mul Q e o h C J) (hf : am_mul Q e o h F R) :
    ro_less Q e o F C ∧ ∃ v, ro_positive Q e o v ∧ IntrinsicSum Q V v W ∧ IntrinsicSum Q R v J := by
  obtain ⟨v,pv,vw⟩ := rise
  obtain ⟨p,ad⟩ := (an_group w).reversible.toProbeSum.total a d
  have pr := thermal_regroup w ad down first
  have pj := thermal_regroup w (an_swap w ad) up (an_swap w last)
  obtain ⟨z,rv⟩ := (an_group w).reversible.toProbeSum.total R v
  have zj := (an_group w).cancel (az_rotate w pr rv vw) pj am_refl
  have rj := (ag_rows w am_refl am_refl zj).mp rv
  exact ⟨(ro_dilate w ph hf hc).mpr ⟨v,pv,rj⟩,v,pv,vw,rj⟩

#print axioms thermal_channel_gain
#print axioms thermal_channel_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

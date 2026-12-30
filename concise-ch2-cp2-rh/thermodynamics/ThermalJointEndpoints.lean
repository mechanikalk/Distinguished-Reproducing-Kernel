import ThermalEntropyOrder
import ThermalVariation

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

/-- Put the direct interval through the two evaluations. The
    displacement, scale, step and energy change are shared by
    every comparison in the conclusion. -/
theorem thermal_joint_endpoints (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (first : ModeGeometry Q e o K L r s T x W p q A G N)
    (next : ModeGeometry Q e o K L r s S y z i j B H R)
    (pt : ro_positive Q e o T) (ps : ro_real_square Q e o S)
    (pp : ro_positive Q e o p) (pq : ro_positive Q e o q) (lt : ro_less Q e o S T) :
    ∃ h d U V g X₁ X₂ A₁ A₂ B₁ B₂ F a b l u m n,
      IntrinsicSum Q S h T ∧ ro_positive Q e o h ∧ IntrinsicSum Q B d A ∧
      ro_positive Q e o d ∧ am_mul Q e o T A U ∧ am_mul Q e o S B V ∧
      IntrinsicSum Q V g U ∧ ro_positive Q e o g ∧
      am_mul Q e o X₁ y x ∧ am_mul Q e o X₂ z W ∧
      RadialCell Q e o X₁ A₁ B₁ ∧ RadialCell Q e o X₂ A₂ B₂ ∧
      am_mul Q e o X₁ X₂ F ∧ am_mul Q e o F R N ∧
      IntrinsicSum Q A₁ A₂ a ∧ IntrinsicSum Q B₁ B₂ b ∧
      ro_positive Q e o a ∧ ro_positive Q e o b ∧ RadialBand Q e o F a b ∧
      am_mul Q e o S a l ∧ am_mul Q e o h B l ∧
      am_mul Q e o T b u ∧ am_mul Q e o h A u ∧
      am_mul Q e o T d m ∧ am_mul Q e o S d n ∧ IntrinsicSum Q m l g ∧ IntrinsicSum Q n u g ∧
      (∀ z c v, EndpointTrial Q e o T S l u z c v ↔ am_mul Q e o c d z ∧ am_mul Q e o c g v) ∧
      (∀ z c, EndpointTrial Q e o T S l u z c g ↔ SameRow Q z d ∧ SameRow Q c e) ∧
      (ro_positive Q e o S →
        ∃ C Z Y k J E I m n q v p t x y, am_mul Q e o S C T ∧
          (∃ a, hs_pair Q e o true e a e a C) ∧ am_mul Q e o C C Z ∧ am_mul Q e o Z F Y ∧
          IntrinsicSum Q h h k ∧ IntrinsicSum Q g k J ∧ ro_positive Q e o J ∧
          IntrinsicSum Q r A E ∧ IntrinsicSum Q r B I ∧
          am_mul Q e o T E m ∧ am_mul Q e o S I n ∧ IntrinsicSum Q n J m ∧
          RadialBand Q e o Y q v ∧ am_mul Q e o T q p ∧ am_mul Q e o S v t ∧
          IntrinsicSum Q d q x ∧ IntrinsicSum Q d v y ∧ EntropyBand Q e o d Y x y ∧
          am_mul Q e o T x J ∧ am_mul Q e o S y J ∧
          (∀ z c, EndpointTrial Q e o T S p t z c J ↔ SameRow Q z d ∧ SameRow Q c e) ∧
          ∀ z c, EntropyBand Q e o d Y z c ↔
            ∃ x y i j, EntropyBand Q e o d F x y ∧ EntropyBand Q e o o Z i j ∧
              IntrinsicSum Q x i z ∧ IntrinsicSum Q y j c) := by
  obtain ⟨c,t,_,_,_,_,d,J,U,V,ct,ct',_,_,_,_,_,_,_,bd,_,pj,_,ta,sb,⟨h,g,sh,hj,vg⟩,order,_⟩ :=
    thermal_variation w k' l' two three first next pt ps pp pq
  obtain ⟨pdt,ba,_⟩ := order lt
  have ph := (ro_pos_iff w).mpr
    ((thermal_translate w ((rc_add_zero w am_refl).mpr am_refl) sh).mpr lt)
  have pd := (ro_pos_iff w).mpr
    ((thermal_translate w ((rc_add_zero w am_refl).mpr am_refl) bd).mpr ba)
  have pg := ro_times w ph pj hj
  have tc := aq_comm w ct (ad_axis w ta)
  obtain ⟨h',tt,_⟩ := am_total w (ad_axis w ta) t
  have th := (an_group w).cancel (ag_distrib w ct' tc tt (am_one_right w (ad_axis w ta))) sh am_refl
  have dh := am_move w tt am_refl am_refl th
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ns := (ro_rise w pr.1 (ro_unit w) three).2
  obtain ⟨X₁,X₂,A₁,A₂,B₁,B₂,F,a,b,l,u,fy,fz,one,second,prod,fr,aa,bb,pa,pb,band,sa,hb,tb,ha⟩ :=
    thermal_mode_cut w ns first next pp pq pdt tc dh ct'
  obtain ⟨m,n,td,sd,ml,nu⟩ := thermal_change_parts w sh bd ta sb vg hb ha
  exact ⟨h,d,U,V,g,X₁,X₂,A₁,A₂,B₁,B₂,F,a,b,l,u,m,n,sh,ph,bd,pd,ta,sb,vg,pg,fy,fz,
    one,second,prod,fr,aa,bb,pa,pb,band,sa,hb,tb,ha,td,sd,ml,nu,
    fun _ _ _ => thermal_trial_family w sh ph.2 td sd ml nu,
    fun _ _ => thermal_trial_fixed w sh ph.2 pg td sd ml nu,
    fun pos => thermal_raw_endpoints w two sh pos ph one second prod aa bb sa tb ta sb vg pg
      td sd ml nu⟩

#print axioms thermal_joint_endpoints
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

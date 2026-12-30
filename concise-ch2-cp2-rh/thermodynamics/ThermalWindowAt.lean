import ThermalWindowJoint
import ThermalWindowMinimum
import ThermalMassFamily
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

/-- The contact measurements suffice for every trial grid. Only
    their two cuts are tested. Recover both quantities at once,
    including the least upper value over the common outputs. -/
theorem thermal_window_at (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s) (five : IntrinsicSum Q r s k)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mp : am_mul Q e o m p e)
    (outer : PeakRatio Q e o K L r s m T) (inner : PeakRatio Q e o K L r s p S)
    (pair : CoupledModes Q e o K L r s m p T S F G j l A N U V)
    (tt : IntrinsicSum Q T T q) (ss : IntrinsicSum Q S S t)
    (yu : IntrinsicSum Q y u e) (pu : ro_positive Q e o u)
    (cg : rc_count Q e o g) (gu : am_mul Q e o g u e) (gg : am_mul Q e o g g R)
    (um : am_mul Q e o u m d)
    (sq : am_mul Q e o s d q) (ra : am_mul Q e o r d a) (aq : IntrinsicSum Q a d q)
    (st : am_mul Q e o s u t) (rb : am_mul Q e o r u b) (bt : IntrinsicSum Q b u t)
    (base : SpanReach Q e o y b) (top : SpanReach Q e o y t)
    (all : ∀ v z, IntrinsicSum Q v z e → ro_positive Q e o z →
      (SpanReach Q e o v b ∧ SpanReach Q e o v t) →
        SpanReach Q e o v e ∧ SpanReach Q e o v q ∧ SpanReach Q e o v a) :
    ∃ n A₁ B₁ A₂ B₂ Z C₁ C₂ G₁ G₂ D W J,
      am_mul Q e o n T m ∧ am_mul Q e o n S e ∧ ro_positive Q e o Z ∧
      (∃ v, EmittedProduct Q e o K L n m e
        (TotalReport Q e o A₁ B₁) (TotalReport Q e o A₂ B₂) v ∧
        ro_positive Q e o v ∧ ro_less Q e o v Z) ∧
      (∀ x, (∀ v, EmittedProduct Q e o K L n m e
        (TotalReport Q e o A₁ B₁) (TotalReport Q e o A₂ B₂) v → RadialLe Q e o v x) ↔
        RadialLe Q e o Z x) ∧
      IntrinsicSum Q q C₁ e ∧ IntrinsicSum Q a C₂ e ∧
      IntrinsicSum Q t G₁ e ∧ IntrinsicSum Q b G₂ e ∧
      WindowBox Q e o y u C₁ C₂ G₁ G₂ D ∧
      WindowBox Q e o y u e e e e W ∧ WindowBox Q e o y u d d u u J ∧
      rc_count Q e o D ∧ ro_positive Q e o D ∧ rc_count Q e o W ∧ rc_count Q e o J ∧
      am_mul Q e o R R W ∧ am_mul Q e o m m J ∧ am_mul Q e o D N W ∧ am_mul Q e o D Z J ∧
      ∀ v z, IntrinsicSum Q v z e → ro_positive Q e o z →
        SpanReach Q e o v b → SpanReach Q e o v t →
        ∃ L₁ L₂ X₁ X₂ D' W' J' i j l', IntrinsicSum Q q L₁ e ∧ IntrinsicSum Q a L₂ e ∧
          IntrinsicSum Q t X₁ e ∧ IntrinsicSum Q b X₂ e ∧
          WindowBox Q e o v z L₁ L₂ X₁ X₂ D' ∧
          WindowBox Q e o v z e e e e W' ∧ WindowBox Q e o v z d d u u J' ∧
          RankRange Q e o (WindowRank Q e o v z u) i ∧
          am_mul Q e o z i u ∧ am_mul Q e o i i j ∧ am_mul Q e o j j l' ∧
          am_mul Q e o l' D D' ∧ am_mul Q e o l' W W' ∧ am_mul Q e o l' J J' ∧
          ((SameRow Q z u ∧ SameRow Q D' D ∧ SameRow Q W' W ∧ SameRow Q J' J) ∨
            (ro_less Q e o z u ∧ ro_less Q e o D D' ∧ ro_less Q e o W W' ∧ ro_less Q e o J J')) ∧
          am_mul Q e o D' N W' ∧ am_mul Q e o D' Z J' ∧
          ∀ N' Z', (∃ d' w' j', WindowBox Q e o v z L₁ L₂ X₁ X₂ d' ∧
            WindowBox Q e o v z e e e e w' ∧ WindowBox Q e o v z d d u u j' ∧
            am_mul Q e o d' N' w' ∧ am_mul Q e o d' Z' j') ↔ SameRow Q N' N ∧ SameRow Q Z' Z := by
  obtain ⟨h,n,_,_,_,_,_,_,_,_,_,_,_,_,_,_,mh,hh,_,atm,ase,out,inside,_⟩ :=
    thermal_contact_fit w k' l' two three five cm nm mp
  have tm := am_move w atm am_refl (thermal_peak_ratio_unique w outer out) am_refl
  have se := am_move w ase am_refl (thermal_peak_ratio_unique w inner inside) am_refl
  obtain ⟨A₁,B₁,Z₁,A₂,B₂,Z₂,Z,_,_,_,_,first,last,_,_,prod,pz,_,_,
    cov,law,win,cov',law',win',_,_,reports⟩ :=
    thermal_mass_family w k' l' two three cm nm mh hh
  obtain ⟨strict,close,sup⟩ := reports _ _ cov law win cov' law' win'
  obtain ⟨v,_,hit,_⟩ := close e (ro_unit w)
  obtain ⟨_,six,_⟩ := am_total w (ad_axis w sq) r
  have pm : ro_positive Q e o m := ⟨roc_nonnegative w cm,nm⟩
  have joint := fun {v z : X} (vz : IntrinsicSum Q v z e) =>
    thermal_window_joint w k' l' two three five six cm nm mh hh tm se pair
      first last prod tt ss (ro_times w pu pm um) pu sq ra aq st rb bt vz
  obtain ⟨endpt,rq,rc⟩ := all y u yu pu ⟨base,top⟩
  obtain ⟨C₁,C₂,G₁,G₂,D,W,J,qc,ac,tg,bg,rd,ru,_,_,_,_,den,full,gap,cd,pd,cw,cj,dn,dz,_⟩ :=
    joint yu pu endpt rq rc top base
  obtain ⟨rr,mm⟩ := thermal_window_minimum w cm pm um yu pu cg (am_reverse w gu) gg
    endpt rd ru full gap
  refine ⟨n,A₁,B₁,A₂,B₂,Z,C₁,C₂,G₁,G₂,D,W,J,tm,se,pz,⟨v,hit,strict v hit⟩,sup,
    qc,ac,tg,bg,den,full,gap,cd,pd,cw,cj,rr,mm,dn,dz,?_⟩
  intro v' z vz ps rb' rt'
  obtain ⟨end',rq',ra'⟩ := all v' z vz ps ⟨rb',rt'⟩
  obtain ⟨L₁,L₂,X₁,X₂,D',W',J',ql,al,tx,bx,rd',ru',_,_,_,_,bb,ww,jj,_,_,_,_,bn,bz,only⟩ :=
    joint vz ps end' rq' ra' rt' rb'
  obtain ⟨i,j,l,win,zi,ii,jj',dd,scale,small,change⟩ :=
    thermal_window_increase w cm pm um pu mm pz pd full.2.1 dn dz vz ps rd' ru' jj bn bz
  exact ⟨L₁,L₂,X₁,X₂,D',W',J',i,j,l,ql,al,tx,bx,bb,ww,jj,win,zi,ii,jj',dd,scale,small,
    change,bn,bz,only⟩

#print axioms thermal_window_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

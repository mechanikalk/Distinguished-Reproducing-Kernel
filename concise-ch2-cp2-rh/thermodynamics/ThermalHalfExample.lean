import ThermalColdPair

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

/-- At four copies against one, the first measured quadrance
    coincides with the nonzero shift that suppresses the second
    channel. Moving to six copies changes both normalized readings. -/
theorem thermal_half_example (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (five : IntrinsicSum Q r s k) :
    ∃ a a' T S Y B Z Y' B' Z' x W p q A G E N i v R y z u l J F H,
      IntrinsicSum Q r r a ∧ IntrinsicSum Q a r a' ∧
      am_mul Q e o a T e ∧ am_mul Q e o a' S e ∧ ro_positive Q e o S ∧ ro_less Q e o S T ∧
      ModeReading Q e o K L a e Y B Z ∧ ModeReading Q e o K L a' e Y' B' Z' ∧
      ModeGeometry Q e o K L r s T x W p q A G N ∧ ModeGeometry Q e o K L r s S y z u l J F H ∧
      IntrinsicSum Q x W E ∧ am_mul Q e o s x i ∧ am_mul Q e o a v r ∧
      IntrinsicSum Q v v e ∧ am_mul Q e o r T v ∧
      am_mul Q e o R Z' Z ∧ ShiftFit Q e o v E N R ∧ ShiftFit Q e o v x i R ∧
      ro_less Q e o J A ∧ ro_less Q e o H N := by
  have ce := count_one w
  have cr := rc_succ ce two
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  obtain ⟨a,rr⟩ := (an_group w).reversible.toProbeSum.total r r
  have low : ro_less Q e o r a := ⟨r,pr,rr⟩
  have ca := count_add w cr cr rr
  obtain ⟨T,Y,B,Z,x,W,p,q,A,G,E,N,_,_,_,_,_,i,atb,pt,read,_,geo,_,_,xw,_,_,_,_,pp,pq,_,
    _,_,_,_,_,_,_,sx,_,_,_,shift⟩ := thermal_mode_record w k' l' two three five ca ce
      (am_one_live w) two low
  obtain ⟨a',v,Y',B',Z',R,ar,av,rd',_,rz,_,fit,half,count⟩ := shift r cr pr.2
  have vv := count.mpr rr
  have pa := ro_rise w pr.1 pr rr
  obtain ⟨t,tt⟩ := (an_group w).reversible.toProbeSum.total T T
  obtain ⟨h,ah,_⟩ := am_total w (ad_axis w atb) t
  have tv := (am_cancel w pa.2 ah av).mpr ((an_group w).single (ag_distrib w tt atb atb ah) two)
  have rv := am_move w (thermal_twice w two tt) am_refl am_refl tv
  have next : ro_less Q e o a a' := ⟨r,pr,ar⟩
  obtain ⟨S,_,_,_,y,z,u,l,J,F,_,H,_,_,_,_,_,_,as',ps,_,_,geo',_⟩ :=
    thermal_mode_record w k' l' two three five (count_add w ca cr ar) ce
      (am_one_live w) two (ro_trans w low next)
  obtain ⟨g,ag,_⟩ := am_total w (ad_axis w atb) S
  obtain ⟨j,rj,_⟩ := am_total w (am_star_axis w (ro_self w pr.1)) S
  have lt := (ro_dilate w pa ag atb).mpr ⟨j,ro_times w pr ps rj,ad_right w (an_group w) ar ag rj as'⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,order,_⟩ :=
    thermal_variation w k' l' two three geo geo' pt ps.1 pp pq
  exact ⟨a,a',T,S,Y,B,Z,Y',B',Z',x,W,p,q,A,G,E,N,i,v,R,y,z,u,l,J,F,H,rr,ar,atb,as',
    ps,lt,read,rd',geo,geo',xw,sx,av,vv,rv,rz,fit,half.mpr vv,(order lt).2⟩

#print axioms thermal_half_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

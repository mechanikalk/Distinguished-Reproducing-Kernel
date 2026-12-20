import ThermalPairedTrial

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

/-- At each ratio below the unit one measured square tests both
    trial coefficients against the other pair. Neither trial gets
    an independent input point or reference weight. -/
theorem thermal_trial_ratio (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bb : IntrinsicSum Q b b n) (low : ro_less Q e o n a)
    (two : IntrinsicSum Q e e j) (three : IntrinsicSum Q j e s)
    (eu : IntrinsicSum Q e u o) (sg : am_mul Q e o s G u) (rw : am_mul Q e o j W u)
    (trial : UpperTest Q e o K L a b G W Y B)
    (other : UpperTest Q e o K L a b G W Z U)
    (pr : ro_positive Q e o r) (re : ro_less Q e o r e) :
    (∀ c, am_mul Q e o r Y c → ro_less Q e o c Z) ∧
    (∀ c, am_mul Q e o r B c → ro_less Q e o c U) := by
  obtain ⟨p,d,g,i,pp,pe,pd,rd,rp,dd,ig⟩ := thermal_ratio_gap w pr re
  obtain ⟨x,y,q,R,S,V,H,T,E,C,J,P₀,v,z,nx,step,row,px,av,vv,ve,vc,pos,pz,pv,eh,ps,sr,lt⟩ :=
    thermal_near_step w k' l' ca cb nb bb low pp pe
  obtain ⟨sv,x',y',q',R',S',V',H',T',E',C',J',nx',next,outer,rr,ss,hh,ze⟩ :=
    thermal_square_step w k' l' nb step row px av pos vv ve vc ps sr
  obtain ⟨_,A,F,_,raw,_⟩ := thermal_raw_shell w k' l' two three eu sg rw row
  obtain ⟨_,A',F',_,raw',_⟩ := thermal_raw_shell w k' l' two three eu sg rw outer
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨a₂,aa⟩ := add A A
  obtain ⟨a₄,aa'⟩ := add a₂ a₂
  obtain ⟨pa,big⟩ := thermal_double_raw w k' l' two three eu sg rw row outer eh hh raw raw' aa aa'
  have pa₂ := ro_rise w pa.1 pa aa
  have pa₄ := ro_rise w pa₂.1 pa₂ aa'
  have pa' := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pa₄) big)
  obtain ⟨h,ph,rh⟩ := lt
  obtain ⟨l,pl,sl⟩ := ro_trans w sr ⟨h,ph,rh⟩
  have vr := az_diff_axis w (ad_axis w ss) (ad_axis w rr) sv
  obtain ⟨m,vm,_⟩ := am_total w vr h
  obtain ⟨k,vk,_⟩ := am_total w vr l
  have pv' : ro_positive Q e o V := by
    obtain ⟨c,pc,sc⟩ := sr
    exact ro_pos_transfer w pc ((an_group w).cancel sc sv am_refl)
  have pm := ro_times w pv' ph vm
  have pk := ro_times w pv' pl vk
  have psr := ro_rise w ps.1 pv' sv
  obtain ⟨w₁,p₁,_⟩ := am_total w (am_star_axis w (ro_self w pp.1)) A
  obtain ⟨w₂,p₂,_⟩ := am_total w (am_star_axis w (ro_self w pp.1)) A'
  obtain ⟨_,_,_,_,_,_,_,rm,sn,ij,kk,mk,nj,ah,ma,_,_,ct⟩ :=
    thermal_paired_trial w trial nx step row ve nx' next outer ze sv rr ss rh sl vm vk
      raw raw' pa pa' pv pz p₁ p₂
  obtain ⟨_,_,_,_,_,_,_,rm',sn',ij',kk',mk',nj',ah',_,bu,ny,_⟩ :=
    thermal_paired_trial w other nx step row ve nx' next outer ze sv rr ss rh sl vm vk
      raw raw' pa pa' pv pz p₁ p₂
  exact ⟨fun _ ry => thermal_test_residual w pr pd rd rp dd ig pa aa aa' big p₁ p₂ ma bu ct ny
    ps ⟨l,pl,sl⟩ pm ij ij' sn sn' nj nj' ah ah' ry,
    fun _ rb => thermal_test_residual w pr pd rd rp dd ig pa aa aa' big p₁ p₂ ma bu ct ny
      psr ⟨h,ph,rh⟩ pk kk kk' rm rm' mk mk' ah ah' rb⟩

#print axioms thermal_trial_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

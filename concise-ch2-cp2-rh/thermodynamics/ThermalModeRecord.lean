import ThermalJointGain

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

/-- The two counted measurements produce two actual compact
    points and their product shell. A single positive range gives
    every test below. No temperature is supplied as input. -/
theorem thermal_mode_record (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (five : IntrinsicSum Q r s k)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bd : IntrinsicSum Q b b d) (low : ro_less Q e o d a) :
    ∃ T Y B Z x W p q A G E N U H F z j i, am_mul Q e o a T b ∧ ro_positive Q e o T ∧
      ModeReading Q e o K L a b Y B Z ∧ ro_positive Q e o Z ∧
      ModeGeometry Q e o K L r s T x W p q A G N ∧
      am_mul Q e o s Y p ∧ am_mul Q e o r B q ∧
      IntrinsicSum Q x W E ∧ am_mul Q e o T E U ∧
      IntrinsicSum Q r A E ∧ IntrinsicSum Q e H N ∧ IntrinsicSum Q A G H ∧
      ro_positive Q e o p ∧ ro_positive Q e o q ∧ ro_positive Q e o A ∧
      ro_positive Q e o G ∧ ro_positive Q e o H ∧
      am_mul Q e o r A F ∧ IntrinsicSum Q F H z ∧ am_mul Q e o k p z ∧
      am_mul Q e o r W j ∧ IntrinsicSum Q N j i ∧ am_mul Q e o s x i ∧
      (∃ y, hs_pair Q e o true e y e y N) ∧ ShiftFit Q e o e A G N ∧
      (∀ m g I c, ro_positive Q e o m → am_mul Q e o m k g →
        IntrinsicSum Q e g I → am_mul Q e o I d c →
        ∃ h i j, am_mul Q e o m z h ∧ am_mul Q e o m A i ∧ am_mul Q e o m H j ∧
          ro_positive Q e o i ∧ ro_less Q e o i j ∧ ro_less Q e o j h ∧
          (ro_less Q e o h e ↔ ro_less Q e o c a) ∧
          (SameRow Q h e ↔ SameRow Q c a) ∧ (ro_less Q e o e h ↔ ro_less Q e o a c)) ∧
      ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
        ∃ a' v y b' z' R, IntrinsicSum Q a c a' ∧ am_mul Q e o a v c ∧
          ModeReading Q e o K L a' b y b' z' ∧ ro_positive Q e o z' ∧
          am_mul Q e o R z' Z ∧ (∀ l, am_mul Q e o l z' Z ↔ SameRow Q l R) ∧
          ShiftFit Q e o v E N R ∧
          (ShiftFit Q e o v x i R ↔ IntrinsicSum Q v v e) ∧
          (IntrinsicSum Q v v e ↔ IntrinsicSum Q c c a) := by
  obtain ⟨T,Y,B,Z,x,W,E,N,U,atb,pt,_,read,_,py,pb,pz,yb,zb,px,pw,channels,xw,prod,te,
    _,_,_,_,_,_,_,_,_,_,_,_,shifts,_⟩ := thermal_response w k' l' two three ca cb nb bd low
  obtain ⟨p,q,u,v,R,C,sy,ex,rb,ew,tx,tw,ru,sy',rv,sb,_⟩ := channels
  have rup := am_move w ru am_refl am_refl (am_congr w sy' sy am_refl am_refl)
  obtain ⟨A,G,H,F,z,j,i,pq,pg,ag,re,en,pp,pq',pA,pG,pH,ra,fh,kp,rw,nj,sx⟩ :=
    thermal_excess_pair w two three five py pb sy rb zb yb ex ew xw prod
  obtain ⟨y,t,l,d₁,c₁,j₁,rx,yp,yl,_,xt,_,_⟩ := thermal_excess_shell w k' l' pp ex
  obtain ⟨y',t',l₂,d₂,c₂,j₂,rW,yq,yl',_,wt,_,pt'⟩ := thermal_excess_shell w k' l' pq' ew
  obtain ⟨rt,g,rg,sg⟩ := thermal_channel_quadrances w px pw pt' tx tw rup rv sb rb xt wt
  have geo : ModeGeometry Q e o K L r s T x W p q A G N :=
    ⟨t,t',g,l,l₂,y,y',d₁,c₁,j₁,d₂,c₂,j₂,rt,rg,sg,rx,yp,yl,rW,yq,yl',pq,pg,prod⟩
  have pd := ro_rise w (roc_nonnegative w cb) ⟨roc_nonnegative w cb,nb⟩ bd
  have pa := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pd) low)
  refine ⟨T,Y,B,Z,x,W,p,q,A,G,E,N,U,H,F,z,j,i,atb,pt,read,pz,geo,sy,rb,xw,te,re,en,ag,
    pp,pq',pA,pG,pH,ra,fh,kp,rw,nj,sx,thermal_realize w rx.1 rW.1 prod,
    thermal_normal_endpoint w k' l' two three geo,
    thermal_joint_gain w two pa px atb bd rt xt ex kp ra fh ag pA pG,?_⟩
  intro c cc nc
  obtain ⟨a',v',ac,av,y₀,b',z',R',rd,pz',_,rz,only,fit⟩ := shifts c cc
  have nv : ¬ SameRow Q v' o := fun zero => nc ((am_zero w av).mpr (.inr zero))
  exact ⟨a',v',y₀,b',z',R',ac,av,rd,pz',rz,only,fit,thermal_half_shift w two pw xw rw nj nv fit,
    thermal_count_half w pa.2 av⟩

#print axioms thermal_mode_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import ThermalFactorProbe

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

/-- Recover the count and the individual factors at the very same
    three counts that measure the energy. No polynomial fit, factor
    count or temperature is supplied to the result. -/
theorem thermal_factor_readings (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (five : IntrinsicSum Q r s k)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bd : IntrinsicSum Q b b d) (low : ro_less Q e o d a) :
    ∃ T Y B Z x W p q A G N E U u v y₁ b₁ z₁ y₂ b₂ z₂ R S,
      am_mul Q e o a T b ∧ ro_positive Q e o T ∧
      ModeReading Q e o K L a b Y B Z ∧ ro_positive Q e o Z ∧
      ModeGeometry Q e o K L r s T x W p q A G N ∧ ro_less Q e o W x ∧
      IntrinsicSum Q x W E ∧ am_mul Q e o T E U ∧
      IntrinsicSum Q a a u ∧ IntrinsicSum Q a u v ∧
      ModeReading Q e o K L u b y₁ b₁ z₁ ∧ ModeReading Q e o K L v b y₂ b₂ z₂ ∧
      ro_positive Q e o z₁ ∧ ro_positive Q e o z₂ ∧
      am_mul Q e o R z₁ Z ∧ am_mul Q e o S z₂ Z ∧
      ShellProduct Q e o (fun i => SameRow Q i x ∨ SameRow Q i W) r R S ∧
      ∀ allow n, ShellProduct Q e o allow n R S ↔ SameRow Q n r ∧
        (∃ i, allow i ∧ SameRow Q i x) ∧ (∃ j, allow j ∧ SameRow Q j W) := by
  obtain ⟨T,Y,B,Z,x,W,p,q,A,G,E,N,U,H,F,z,j,i,atb,pt,read,pz,geo,_,_,xw,te,_,_,_,
    pp,pq,_,_,_,_,_,_,rw,nj,sx,_,_,_,shift⟩ :=
    thermal_mode_record w k' l' two three five ca cb nb bd low
  obtain ⟨ex,ew,_,_,prod,px,_⟩ := thermal_geometry_read w geo
  have hx := (shell_compact_range w).mpr ⟨p,ex,pp.1⟩
  have hw := (shell_compact_range w).mpr ⟨q,ew,pq.1⟩
  have lt := thermal_factor_apart w two three px pq ew prod rw nj sx
  have pd := ro_rise w (roc_nonnegative w cb) ⟨roc_nonnegative w cb,nb⟩ bd
  have pa := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp pd) low)
  obtain ⟨u,i₁,y₁,b₁,z₁,R,aa,ai,rd₁,pz₁,rz,_,fit₁,_⟩ := shift a ca pa.2
  have pu := ro_rise w pa.1 pa aa
  obtain ⟨v,i₂,y₂,b₂,z₂,S,au,aj,rd₂,pz₂,sz,_,fit₂,_⟩ :=
    shift u (count_add w ca ca aa) pu.2
  have ra := ad_axis w atb
  have first := thermal_factor_probe w pa.2 ai (am_one_right w ra) fit₁
  have second := thermal_factor_probe w pa.2 aj (aq_comm w (thermal_twice w two aa) ra) fit₂
  have test := thermal_factor_iff w two hx hw xw prod first second
  refine ⟨T,Y,B,Z,x,W,p,q,A,G,N,E,U,u,v,y₁,b₁,z₁,y₂,b₂,z₂,R,S,atb,pt,read,pz,geo,lt,
    xw,te,aa,au,rd₁,rd₂,pz₁,pz₂,rz,sz,?_,test⟩
  exact (test _ r).mpr ⟨am_refl,⟨x,.inl am_refl,am_refl⟩,W,.inr am_refl,am_refl⟩

#print axioms thermal_factor_readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

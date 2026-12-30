import ThermalSecant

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

/-- Construct both repeated readings and the shifted reading
    at every recovered count. The measured difference at the base
    count fixes the calibration for the one-repeat comparison. -/
theorem thermal_predict (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (bb : IntrinsicSum Q b b n) (nn : IntrinsicSum Q n n j) (jn : IntrinsicSum Q j n m)
    (sa : am_mul Q e o s a i) (mk : IntrinsicSum Q m k i) (jl : IntrinsicSum Q j l i)
    (kn : IntrinsicSum Q k n l) (pn : ro_positive Q e o n) (pk : ro_positive Q e o k)
    (ky : am_mul Q e o k Y n) (lb : am_mul Q e o l B n) (yb : am_mul Q e o Y B Z)
    (kx : am_mul Q e o k x i) (lw : am_mul Q e o l W i)
    (px : ro_positive Q e o x) (pw : ro_positive Q e o W)
    (xw : IntrinsicSum Q x W E) (prod : am_mul Q e o x W N)
    (pa : ro_positive Q e o a) (en : IntrinsicSum Q e N t) (eh : IntrinsicSum Q E h t) :
    (∀ c, rc_count Q e o c → ∃ d v, IntrinsicSum Q a c d ∧ am_mul Q e o a v c ∧
          ∃ y b' z R, ModeReading Q e o K L d b y b' z ∧ ro_positive Q e o z ∧
          (∀ U V t, ModeReading Q e o K L d b U V t → SameRow Q t z) ∧
          am_mul Q e o R z Z ∧ (∀ G, am_mul Q e o G z Z ↔ SameRow Q G R) ∧
          ShiftFit Q e o v E N R) ∧
    ∃ u v y₁ b₁ z₁ y₂ b₂ z₂ R S, IntrinsicSum Q a a u ∧ IntrinsicSum Q a u v ∧
      ModeReading Q e o K L u b y₁ b₁ z₁ ∧ ModeReading Q e o K L v b y₂ b₂ z₂ ∧
      ro_positive Q e o z₁ ∧ ro_positive Q e o z₂ ∧
      am_mul Q e o R z₁ Z ∧ am_mul Q e o S z₂ Z ∧
      ShiftFit Q e o e E N R ∧ ShiftFit Q e o r E N S ∧
      (∀ i j, ShiftFit Q e o e i j R ∧ ShiftFit Q e o r i j S ↔
        SameRow Q i E ∧ SameRow Q j N) ∧
      ∀ i j, (ShiftFit Q e o e i j R ∧ ∃ z, IntrinsicSum Q e j z ∧ IntrinsicSum Q i h z) ↔
        SameRow Q i E ∧ SameRow Q j N := by
  have shift := fun {c d v} (cc : rc_count Q e o c) (ac : IntrinsicSum Q a c d)
    (av : am_mul Q e o a v c) => thermal_shift_reading w k' l' ca cb nb two three bb nn jn
      sa mk jl kn pn pk ky lb yb kx lw px pw xw prod pa cc ac av
  have ra := am_star_axis w (rc_self w ca)
  constructor
  · intro c cc
    obtain ⟨d,ac⟩ := (an_group w).reversible.toProbeSum.total a c
    obtain ⟨v,va⟩ := ap_divide w ra (am_star_axis w (rc_self w cc)) pa.2
    have av := aq_comm w va ra
    obtain ⟨y,b',z,R,read,pz,only,rz,fit,_⟩ := shift cc ac av
    refine ⟨d,v,ac,av,y,b',z,R,read,pz,only,rz,?_,fit⟩
    intro G
    have zz := am_star_axis w (ro_self w pz.1)
    exact ⟨fun gz => (am_cancel w pz.2 (aq_comm w gz zz) (aq_comm w rz zz)).mpr am_refl,
      fun gr => am_move w rz (am_rev gr) am_refl am_refl⟩
  obtain ⟨u,aa⟩ := (an_group w).reversible.toProbeSum.total a a
  obtain ⟨v,au⟩ := (an_group w).reversible.toProbeSum.total a u
  obtain ⟨y₁,b₁,z₁,R,rd₁,pz₁,_,rz,first,_⟩ := shift ca aa (am_one_right w ra)
  obtain ⟨y₂,b₂,z₂,S,rd₂,pz₂,_,sz,next,_⟩ := shift (count_add w ca ca aa) au
    (aq_comm w (thermal_twice w two aa) ra)
  exact ⟨u,v,y₁,b₁,z₁,y₂,b₂,z₂,R,S,aa,au,rd₁,rd₂,pz₁,pz₂,rz,sz,first,next,
    thermal_fit_unique w two first next,thermal_fit_calibrated w two first en eh⟩

#print axioms thermal_predict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

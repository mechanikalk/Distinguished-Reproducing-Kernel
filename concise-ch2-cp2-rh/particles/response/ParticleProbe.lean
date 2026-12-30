import ParticleAction
import ParticleWeight

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Test an output multiplier on one measured observation on
    each attained order shell. No prescribed value or label. -/
def RadialGain (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (l a b c d A E F G : X) : Prop :=
  ∀ u, SectionOrder Q e o K u → ∃ x q s m B C D y z,
    DegreeRow Q e o K x u q s m B C D ∧
    RayValue Q e o q a b c d y ∧ RayValue Q e o q A E F G z ∧ am_mul Q e o l y z

def RadialLive (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (a b c d : X) : Prop :=
  ∃ x u q s m B C D y, DegreeRow Q e o K x u q s m B C D ∧
    RayValue Q e o q a b c d y ∧ ¬ SameRow Q y o

/-- Observe the output of the formal flux action on a nonblank
    scalar profile. The comparison is made at actual shell points. -/
def RadialMode (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (U V r t k l a b c d : X) : Prop :=
  Aligned Q e a ∧ Aligned Q e b ∧ Aligned Q e c ∧ Aligned Q e d ∧ RadialLive Q e o K a b c d ∧
    ∃ A E F G, Aligned Q e A ∧ Aligned Q e E ∧ Aligned Q e F ∧ Aligned Q e G ∧
      FluxAction Q e o U V r t k a b c d A E F G ∧ RadialGain Q e o K l a b c d A E F G

theorem particle_ray_total (w : rw_marked Q e o f M D₀ P) (rq : Aligned Q e q) (a b c d : X) :
    ∃ z, RayValue Q e o q a b c d z := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨v,qq,_⟩ := am_total w rq q
  have rv := am_closed w qq rq
  obtain ⟨i,vc,_⟩ := am_total w rv c
  obtain ⟨j,vd,_⟩ := am_total w rv d
  obtain ⟨g,ai⟩ := add a i
  obtain ⟨h,bj⟩ := add b j
  obtain ⟨k,qh,_⟩ := am_total w rq h
  obtain ⟨z,gk⟩ := add g k
  exact ⟨z,v,i,j,g,h,k,qq,vc,vd,ai,bj,qh,gk⟩

/-- The unit initial coefficient supplies a measured live value
    without choosing a nonzero radius or dividing by quadrance. -/
theorem particle_live_origin (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (b c d : X) :
    RadialLive Q e o K e b c d := by
  obtain ⟨q,s,m,B,C,D,row⟩ := particle_row_at w kc lp two three (ap_zero w o)
  have eo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2
  obtain ⟨_,_,_,eq⟩ := (zonal_coordinate (sign:=true) w row.1 am_refl eo).mp row.2.1
  have qo := am_congr w eq am_one_left am_refl am_refl
  have z := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have zero : ∀ y, am_mul Q e o q y o :=
    fun _ => am_move w am_zero_left qo am_refl am_refl
  exact ⟨o,o,q,s,m,B,C,D,e,row,⟨o,o,o,e,b,o,zero q,am_zero_left,am_zero_left,eo,
    (z b).2,zero b,eo⟩,am_one_live w⟩

/-- A common multiplier at the four observations is equivalent
    to one on every coefficient of the input and output. -/
theorem particle_gain_readings (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (rA : Aligned Q e A) (rE : Aligned Q e E) (rF : Aligned Q e F) (rG : Aligned Q e G) :
    RadialGain Q e o K l a b c d A E F G ↔
      am_mul Q e o l a A ∧ am_mul Q e o l b E ∧ am_mul Q e o l c F ∧ am_mul Q e o l d G := by
  constructor
  · intro gain
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,lz⟩ := gain e
      ((particle_spectrum w kc two three).mpr (.inr (.inl am_refl)))
    have rl := ad_axis w lz
    obtain ⟨i,la,_⟩ := am_total w rl a
    obtain ⟨j,lb,_⟩ := am_total w rl b
    obtain ⟨n,lc,_⟩ := am_total w rl c
    obtain ⟨v,ld,_⟩ := am_total w rl d
    have eq : SameRow Q i A ∧ SameRow Q j E ∧ SameRow Q n F ∧ SameRow Q v G := by
      apply particle_identify w kc lp two three third twice
        (am_closed w la ra) (am_closed w lb rb) (am_closed w lc rc) (am_closed w ld rd) rA rE rF rG
      intro u order
      obtain ⟨x,q,s,m,B,C,D,y,z,row,first,last,ly⟩ := gain u order
      exact ⟨x,q,s,m,B,C,D,z,row,particle_ray_scale w first la lb lc ld ly,last⟩
    exact ⟨am_move w la am_refl am_refl eq.1,am_move w lb am_refl am_refl eq.2.1,
      am_move w lc am_refl am_refl eq.2.2.1,am_move w ld am_refl am_refl eq.2.2.2⟩
  rintro ⟨la,lb,lc,ld⟩ u order
  obtain ⟨_,_,⟨a',z,hit,_⟩,power⟩ := order
  obtain ⟨_,_,pow,_⟩ := power e a' a' z am_one_left hit
  obtain ⟨x,q,s,m,B,C,D,row⟩ := particle_row_count w kc lp two three (rpow_count pow)
  obtain ⟨_,_,_,_,_,_,qq,_⟩ := particle_row_normal w kc lp two three row
  obtain ⟨y,read⟩ := particle_ray_total w (ad_axis w qq) a b c d
  obtain ⟨_,ly,_⟩ := am_total w (ad_axis w la) y
  exact ⟨x,q,s,m,B,C,D,y,_,row,read,particle_ray_scale w read la lb lc ld ly,ly⟩

#print axioms RadialGain
#print axioms RadialLive
#print axioms RadialMode
#print axioms particle_ray_total
#print axioms particle_live_origin
#print axioms particle_gain_readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

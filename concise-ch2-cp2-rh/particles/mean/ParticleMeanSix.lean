import ParticleMeanStep

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' E' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Every exact triple yields six distinct two-input graphs.
    This conclusion uses no choice of an exchange representative. -/
theorem particle_mean_six (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (kr : TableAction K R') (ab : am_mul Q e o a b e)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (nm : ¬ SameRow Q m o) (me : ¬ SameRow Q m e)
    (low : ∀ H', PowerSpace Q e o K r H' → Equivalent (OuterReading Q e o F' H' x) H')
    (high : ∀ H', PowerSpace Q e o K r H' → Equivalent (OuterReading Q e o G' H' x) H') :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let apart := fun (H' I' : X → X → Prop) =>
      (∀ D', ¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o G' D' x)) ∧
      (¬ ∀ x, Equivalent (OuterReading Q e o F' H' x) (OuterReading Q e o F' I' x)) ∧
      (¬ ∀ x, Equivalent (OuterReading Q e o G' H' x) (OuterReading Q e o G' I' x))
    (∀ H' I' J', cycle H' I' J' → (read H' I' J' ↔
      ∃ i j k, H' e i ∧ H' f k ∧ CyclicMean Q e o t x y z H' j ∧
      am_mul Q e o j Z e ∧ am_star Q e o i k ∧
      (∃ n h, NormAt Q e o i n ∧ am_mul Q e o t n h ∧ am_mul Q e o r h e))) →
    (∀ H' I' J', cycle H' I' J' → read H' I' J' →
      ∃ i c h, H' e i ∧ I' e c ∧ J' e h ∧ am_mul Q e o m i c ∧ am_mul Q e o m c h ∧
        am_mul Q e o m h i ∧ ¬ SameRow Q i o ∧ ¬ SameRow Q c o ∧ ¬ SameRow Q h o ∧
        ¬ SameRow Q i c ∧ ¬ SameRow Q c h ∧ ¬ SameRow Q h i ∧
        apart H' I' ∧ apart I' J' ∧ apart J' H') := by
  intro cycle read apart equation H' I' J' orbit hit
  obtain ⟨i,_,_,ei,_,_,_,_,n,h,ni,tn,rh⟩ := (equation H' I' J' orbit).mp hit
  have live : ¬ SameRow Q i o := by
    intro io
    have no := (norm_zero w ni).mpr io
    have ho := (am_zero w tn).mpr (.inr no)
    exact am_one_live w ((am_zero w rh).mpr (.inr ho))
  obtain ⟨ph,pi,pj,ih,ji,hj⟩ := orbit
  obtain ⟨c,ec,mi,nc,ic,hi⟩ := particle_mean_step w kc two three first second kr ab fr gr aa bb
    nm me low high ph pi ih ei live
  obtain ⟨p,ep,mc,np,cp,ij⟩ := particle_mean_step w kc two three first second kr ab fr gr aa bb
    nm me low high pi pj ji ec nc
  obtain ⟨_,eq,mp,_,pq,jh⟩ := particle_mean_step w kc two three first second kr ab fr gr aa bb
    nm me low high pj ph hj ep np
  have qi := particle_section_single w kc two three ph.1 eq ei
  exact ⟨i,c,p,ei,ec,ep,mi,mc,am_move w mp am_refl am_refl qi,live,nc,np,ic,cp,
    fun same => pq (am_trans same (am_rev qi)),hi,ij,jh⟩

#print axioms particle_mean_six
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

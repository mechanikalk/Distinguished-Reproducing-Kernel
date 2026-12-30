import ParticleChannels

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

/-- Formal divergence on coefficients, before testing for proportional
    output. For a weight U X² + V X³, the adjacent derivative readings
    are c = k b and i = j a. The two sums express U c + h = -V i.
    The outer derivative multiplies h by the next count. -/
def FluxEntry (Q : X → X → Prop) (e o U V j k a b z : X) : Prop :=
  ∃ r c i u v h p, IntrinsicSum Q j e k ∧ IntrinsicSum Q k e r ∧
    am_mul Q e o k b c ∧ am_mul Q e o j a i ∧
    am_mul Q e o U c u ∧ am_mul Q e o V i v ∧
    IntrinsicSum Q u h p ∧ IntrinsicSum Q v p o ∧ am_mul Q e o r h z

/-- Evaluate that construction on the four recovered coefficients.
    A cubic has no term following its last one. -/
def FluxAction (Q : X → X → Prop) (e o U V r t k a b c d A E F G : X) : Prop :=
  FluxEntry Q e o U V o e a b A ∧ FluxEntry Q e o U V e r b c E ∧
  FluxEntry Q e o U V r t c d F ∧ FluxEntry Q e o U V t k d o G

theorem particle_entry (w : rw_marked Q e o f M D₀ P) (ru : Aligned Q e U) (rv : Aligned Q e V)
    (cj : rc_count Q e o j) (jk : IntrinsicSum Q j e k)
    (ra : Aligned Q e a) (rb : Aligned Q e b) :
    ∃ z, FluxEntry Q e o U V j k a b z ∧ Aligned Q e z ∧
      ∀ y, FluxEntry Q e o U V j k a b y → SameRow Q y z := by
  have group := an_group w
  obtain ⟨r,kr⟩ := group.reversible.toProbeSum.total k e
  have ck := rc_succ cj jk
  obtain ⟨c,kb,_⟩ := am_total w (am_star_axis w (rc_self w ck)) b
  obtain ⟨i,ja,_⟩ := am_total w (am_star_axis w (rc_self w cj)) a
  obtain ⟨u,uc,_⟩ := am_total w ru c
  obtain ⟨v,vi,_⟩ := am_total w rv i
  obtain ⟨p,vp,_⟩ := group.inverse v
  obtain ⟨h,uh⟩ := group.reversible.onto u p
  have rp := az_diff_axis w (am_closed w vi (am_closed w ja ra)) (am_null w) vp
  have rh := az_diff_axis w (am_closed w uc (am_closed w kb rb)) rp uh
  obtain ⟨z,rz,_⟩ := am_total w (am_star_axis w (rc_self w (rc_succ ck kr))) h
  refine ⟨z,⟨r,c,i,u,v,h,p,jk,kr,kb,ja,uc,vi,uh,vp,rz⟩,am_closed w rz rh,?_⟩
  rintro y ⟨_,_,_,_,_,_,_,_,ks,kb',ja',uc',vi',uh',vp',sy⟩
  have uu := am_congr w uc' uc am_refl (am_congr w kb' kb am_refl am_refl)
  have vv := am_congr w vi' vi am_refl (am_congr w ja' ja am_refl am_refl)
  have pp := an_unique w ((ag_rows w vv am_refl am_refl).mp vp') vp
  have hh := group.cancel ((ag_rows w uu am_refl am_refl).mp uh') uh pp
  exact am_congr w sy rz (group.single ks kr) hh

theorem particle_action (w : rw_marked Q e o f M D₀ P) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e k) (ru : Aligned Q e U) (rv : Aligned Q e V)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d) :
    ∃ A E F G, FluxAction Q e o U V r t k a b c d A E F G ∧
      Aligned Q e A ∧ Aligned Q e E ∧ Aligned Q e F ∧ Aligned Q e G ∧
      ∀ i j n l, FluxAction Q e o U V r t k a b c d i j n l →
        SameRow Q i A ∧ SameRow Q j E ∧ SameRow Q n F ∧ SameRow Q l G := by
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have cr := rc_succ (count_one w) two
  obtain ⟨A,first,rA,f⟩ := particle_entry w ru rv (rc_null am_refl) oe ra rb
  obtain ⟨E,second,rE,g⟩ := particle_entry w ru rv (count_one w) two rb rc
  obtain ⟨F,next,rF,h⟩ := particle_entry w ru rv cr three rc rd
  obtain ⟨G,last,rG,i⟩ := particle_entry w ru rv (rc_succ cr three) four rd (am_null w)
  exact ⟨A,E,F,G,⟨first,second,next,last⟩,rA,rE,rF,rG,
    fun _ _ _ _ other => ⟨f _ other.1,g _ other.2.1,h _ other.2.2.1,i _ other.2.2.2⟩⟩

/-- Recover the old flux equation as an output comparison only
    after the two coefficients of the measured weight are known. -/
theorem particle_entry_flux (w : rw_marked Q e o f M D₀ P) (unit : SameRow Q U e)
    (inv : IntrinsicSum Q e V o) :
    (∃ z, FluxEntry Q e o U V j k a b z ∧ am_mul Q e o l a z) ↔ ZFlux Q e o l j k a b := by
  have rv := az_diff_axis w am_unit (am_null w) inv
  constructor
  · rintro ⟨z,⟨r,c,i,u,v,h,p,jk,kr,kb,ja,uc,vi,uh,vp,rz⟩,lz⟩
    have same := am_congr w uc am_one_left unit am_refl
    have ip := ad_right w (an_group w) inv am_one_left vi am_zero_left
    have pi := an_unique w vp (an_swap w ip)
    exact ⟨r,c,i,h,z,jk,kr,kb,ja,(ag_rows w same am_refl pi).mp uh,rz,lz⟩
  rintro ⟨r,c,i,h,z,jk,kr,kb,ja,ch,rz,lz⟩
  obtain ⟨v,vi,_⟩ := am_total w rv i
  have iv := ad_right w (an_group w) inv am_one_left vi am_zero_left
  exact ⟨z,⟨r,c,i,c,v,h,i,jk,kr,kb,ja,am_move w am_one_left (am_rev unit) am_refl am_refl,
    vi,ch,an_swap w iv,rz⟩,lz⟩

#print axioms FluxEntry
#print axioms FluxAction
#print axioms particle_entry
#print axioms particle_action
#print axioms particle_entry_flux
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

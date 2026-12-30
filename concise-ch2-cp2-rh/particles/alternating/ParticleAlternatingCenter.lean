import ParticleAlternatingGain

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

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

theorem particle_alternating_scalar (w : rw_marked Q e o f M D₀ P)
    (eq : Equivalent R' (am_mul Q e o a)) (sq : am_mul Q e o a a b) :
    PlaneDet Q e o f R' b := by
  have ae := am_one_right w (ad_axis w sq)
  obtain ⟨v,av,_⟩ := am_total w (ad_axis w sq) f
  exact ⟨a,v,(eq e a).mpr ae,(eq f v).mpr av,
    area_scale_right w (wa_scale w (wa_unit w) ae ae) av sq⟩

/-- Recover the cubic constraint using only two area responses.
    Neither coupling membership nor invariance of any cubic is used. -/
theorem particle_alternating_force (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G') (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (left : AreaProduct Q e o f Φ F') (right : AreaProduct Q e o f Ψ G')
    (ck : TableAction K R') (fixF : JointGain Q e o R' Φ e) (fixG : JointGain Q e o R' Ψ e) :
    ∃ a, hs_cube Q e o a e ∧ Equivalent R' (am_mul Q e o a) := by
  obtain ⟨d,det,⟨a,star,da⟩,single,_⟩ := particle_alternating_area w kc lp ck
  have ad := am_reverse w da
  have ra := ad_axis w ad
  have fr := (particle_alternating_gain w kc lp two three pf left ck det ra da).mpr fixF
  have gr := (particle_alternating_gain w kc lp two three pg right ck det ra da).mpr fixG
  have self : Equivalent (am_mul Q e o a) (am_mul Q e o a) := fun _ _ => Iff.rfl
  have central := hs_phase_central w kc lp (am_star_rev w star) ad self
  have one := rpow_one w ra
  have eq := particle_factor_unique w kc lp pair ck central.1 fr gr
    (particle_joint_scalar_gain w kc two three self pf one)
    (particle_joint_scalar_gain w kc two three self pg one) am_refl am_refl
  obtain ⟨b,aa,_⟩ := am_total w ra a
  have bd := single b (particle_alternating_scalar w eq aa)
  exact ⟨a,⟨d,am_move w aa am_refl am_refl bd,ad⟩,eq⟩

/-- The common pointwise stabilizer of the two area readings, both
    invisible on the diagonal, agrees with that of all cubic sections. -/
theorem particle_alternating_center (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G') (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (actions : ∀ R', (TableAction K R' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') ↔
      Equivalent R' (am_mul Q e o e) ∨ Equivalent R' (am_mul Q e o m) ∨ Equivalent R' (am_mul Q e o n))
    (left : AreaProduct Q e o f Φ F') (right : AreaProduct Q e o f Ψ G') (R' : X → X → Prop) :
    (TableAction K R' ∧ JointGain Q e o R' Φ e ∧ JointGain Q e o R' Ψ e) ↔
      (TableAction K R' ∧ ∀ H', PowerSpace Q e o K t H' → SectionMove R' H' H') := by
  constructor
  · rintro ⟨ck,hf,hg⟩
    obtain ⟨a,cube,eq⟩ := particle_alternating_force w kc lp two three pair pf pg left right ck hf hg
    exact ⟨ck,(particle_center_suffices w kc lp two three cube eq).2.2⟩
  intro all
  have ck := all.1
  have useRoot : ∀ a, hs_cube Q e o a e → Equivalent R' (am_mul Q e o a) →
      JointGain Q e o R' Φ e ∧ JointGain Q e o R' Ψ e := by
    rintro a ⟨b,aa,ab⟩ eq
    have ra := ad_axis w aa
    have det := particle_alternating_scalar w eq aa
    have ba := am_reverse w ab
    have one := rpow_one w ra
    exact ⟨(particle_alternating_gain w kc lp two three pf left ck det ra ba).mp
      (particle_joint_scalar_gain w kc two three eq pf one),
      (particle_alternating_gain w kc lp two three pg right ck det ra ba).mp
        (particle_joint_scalar_gain w kc two three eq pg one)⟩
  refine ⟨ck,?_⟩
  rcases (actions R').mp all with eq|eq|eq
  · exact useRoot e ((roots e).mpr (.inl am_refl)) eq
  · exact useRoot m ((roots m).mpr (.inr (.inl am_refl))) eq
  exact useRoot n ((roots n).mpr (.inr (.inr am_refl))) eq

#print axioms particle_alternating_scalar
#print axioms particle_alternating_force
#print axioms particle_alternating_center
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import ParticleRotationAxes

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

/-- Preserving the particular cycle amounts to commuting once
    on the three outputs. -/
theorem particle_rotation_intertwine (kr : TableAction K R') (kt : TableAction K T')
    (ih : SectionMove R' I' H') (ah : SectionMove T' A' H') (bi : SectionMove T' B' I') :
    SectionMove R' B' A' ↔
      ∀ x y z, Chain T' R' x y → Chain R' T' x z → ∀ t, H' y t ↔ H' z t := by
  constructor
  · rintro ba x y z ⟨u,xu,uy⟩ ⟨v,xv,vz⟩ t
    exact (ih uy t).symm.trans ((bi xu t).symm.trans ((ba xv t).trans (ah vz t)))
  intro all x v xv t
  obtain ⟨u,xu⟩ := kt.total x
  obtain ⟨z,vz⟩ := kt.total v
  obtain ⟨y,uy⟩ := kr.total u
  exact (bi xu t).trans ((ih uy t).trans ((all x y z ⟨u,xu,uy⟩ ⟨v,xv,vz⟩ t).trans (ah vz t).symm))

/-- Keeping the original cyclic motion recovers the two axes even
    though we asked only about the quadratic input. -/
theorem particle_rotation_cycle (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ph : SixthPair Q e o a b)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (kr : TableAction K R') (kt : TableAction K T')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (ih : SectionMove R' I' H') (ji : SectionMove R' J' I') (hj : SectionMove R' H' J')
    (pa : PowerSpace Q e o K r A') (pb : PowerSpace Q e o K r B') (pc : PowerSpace Q e o K r C')
    (ah : SectionMove T' A' H') (bi : SectionMove T' B' I') (cj : SectionMove T' C' J') :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let diagonal := fun (T' : X → X → Prop) =>
      ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
        MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
    (∀ T' V', TableAction K T' → TableAction K V' →
      ((∀ x y z, T' x y → V' x z → ∀ t,
        (H' y t ↔ H' z t) ∧ (I' y t ↔ I' z t) ∧ (J' y t ↔ J' z t)) ↔
        Equivalent T' V' ∨ Equivalent V' (Chain T' (am_mul Q e o g)))) →
    (cycle A' B' C' ↔ diagonal T') := by
  intro cycle diagonal lift
  have h := particle_rotation_intertwine kr kt ih ah bi
  have i := particle_rotation_intertwine kr kt ji bi cj
  have j := particle_rotation_intertwine kr kt hj cj ah
  constructor
  · rintro ⟨_,_,_,ba,cb,ac⟩
    have cmp := (lift _ _ (action_chain kt kr) (action_chain kr kt)).mp
      (fun x y z xy xz t => ⟨h.mp ba x y z xy xz t,i.mp cb x y z xy xz t,j.mp ac x y z xy xz t⟩)
    exact particle_rotation_axes w kc lp two three neg ph first second pf pg kr kt fr gr cmp
  rintro ⟨u,v,⟨_,_,un⟩,⟨_,_,vn⟩,fu,gv⟩
  obtain ⟨_,au,_⟩ := am_total w (ad_axis w ph.2.2) u
  obtain ⟨_,bv,_⟩ := am_total w ph.1 v
  have eq := particle_factor_unique w kc lp pair (action_chain kt kr) (action_chain kr kt)
    (particle_mixing_chain w kc two three pf fu fr au)
    (particle_mixing_chain w kc two three pg gv gr bv)
    (particle_mixing_chain w kc two three pf fr fu (aq_comm w au (ad_axis w un)))
    (particle_mixing_chain w kc two three pg gr gv (aq_comm w bv (ad_axis w vn))) am_refl am_refl
  have all := (lift _ _ (action_chain kt kr) (action_chain kr kt)).mpr (.inl eq)
  exact ⟨pa,pb,pc,h.mpr (fun x y z a b t => (all x y z a b t).1),
    i.mpr (fun x y z a b t => (all x y z a b t).2.1),j.mpr (fun x y z a b t => (all x y z a b t).2.2)⟩

#print axioms particle_rotation_intertwine
#print axioms particle_rotation_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

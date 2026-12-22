import ParticleMixingDiagonal
import ParticleMixingTurn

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

/-- All pairs of unit gains occur, uniquely on the full table.
    In particular any two motions preserving the rows commute. -/
theorem particle_mixing_commute (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G') :
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    let diagonal := fun (T' : X → X → Prop) =>
      ∃ a b, NormAt Q e o a e ∧ NormAt Q e o b e ∧
        MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b
    let keeps := fun (T' U' : X → X → Prop) =>
      ∀ H', PowerSpace Q e o K r H' → ∃ C', PowerSpace Q e o K r C' ∧ carries T' U' H' U' C'
    let joint := fun (T' : X → X → Prop) =>
      ∀ H', PowerSpace Q e o K r H' → ∃ C', PowerSpace Q e o K r C' ∧
        carries T' F' H' F' C' ∧ carries T' G' H' G' C'
    (∀ T', TableAction K T' →
      (keeps T' F' ∧ keeps T' G' ↔ diagonal T') ∧
      (joint T' ↔ ∃ s, NormAt Q e o s e ∧ Equivalent T' (am_mul Q e o s)) ∧
      ∀ H' C' i, PowerSpace Q e o K r H' → PowerSpace Q e o K r C' →
        H' e i → ¬ SameRow Q i o → carries T' F' H' F' C' → diagonal T') →
    (∀ a b, NormAt Q e o a e → NormAt Q e o b e → ∃ T', TableAction K T' ∧ TableAction L T' ∧
      MotionGain Q e o T' F' a ∧ MotionGain Q e o T' G' b ∧
      ∀ U', TableAction K U' → MotionGain Q e o U' F' a → MotionGain Q e o U' G' b → Equivalent T' U') ∧
    (∀ T' U', TableAction K T' → TableAction K U' → keeps T' F' → keeps T' G' →
      keeps U' F' → keeps U' G' → Equivalent (Chain T' U') (Chain U' T')) := by
  intro carries diagonal keeps joint rows
  constructor
  · intro a b na nb
    obtain ⟨A',B',scaled,fa,gb⟩ := particle_factor_scale w kc lp two three pair na nb
    obtain ⟨T',kt,lt,graph,_⟩ := particle_square_motion w kc lp scaled pair
    have ft : MotionGain Q e o T' F' a :=
      fun x y i j xy fi fj => fa x i j fi (((graph x y).mp xy j).1.mpr fj)
    have gt : MotionGain Q e o T' G' b :=
      fun x y i j xy gi gj => gb x i j gi (((graph x y).mp xy j).2.mpr gj)
    exact ⟨T',kt,lt,ft,gt,fun _ ku fu gu =>
      particle_factor_unique w kc lp pair kt ku ft gt fu gu am_refl am_refl⟩
  intro T' U' kt ku tf tg uf ug
  obtain ⟨a,b,⟨_,_,au⟩,⟨_,_,bu⟩,ft,gt⟩ := (rows _ kt).1.mp ⟨tf,tg⟩
  obtain ⟨c,d,⟨_,_,cu⟩,⟨_,_,du⟩,fu,gu⟩ := (rows _ ku).1.mp ⟨uf,ug⟩
  obtain ⟨_,ca,_⟩ := am_total w (ad_axis w cu) a
  obtain ⟨_,db,_⟩ := am_total w (ad_axis w du) b
  exact particle_factor_unique w kc lp pair (action_chain kt ku) (action_chain ku kt)
    (particle_mixing_chain w kc two three pf ft fu ca)
    (particle_mixing_chain w kc two three pg gt gu db)
    (particle_mixing_chain w kc two three pf fu ft (aq_comm w ca (ad_axis w au)))
    (particle_mixing_chain w kc two three pg gu gt (aq_comm w db (ad_axis w bu))) am_refl am_refl

#print axioms particle_mixing_commute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

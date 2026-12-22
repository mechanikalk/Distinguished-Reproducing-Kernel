import ParticleMixingTurn
import ParticleMixingCapture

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

/-- Without asking for a period, retaining even one exact pair
    in a row restricts an action fixing the unit. Only the second
    row admits a nonidentity motion, and that motion is forced. -/
theorem particle_mixing_select (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pair : PairResolution Q e o F' G')
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (fx : F' x e) (gx : G' x e)
    (neg : IntrinsicSum Q e g o)
    (kt : TableAction K T') (ft : MotionGain Q e o T' F' e) (gt : MotionGain Q e o T' G' g) (R' : X → X → Prop) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    let retains := fun (T' U' : X → X → Prop) =>
      ∃ H' C', exactGraph H' ∧ exactGraph C' ∧ carries T' U' H' U' C'
    (∀ V' U' s a, TableAction K V' →
      (∀ x z a b c, V' x z → FramePoint Q e o f x a b → am_mul Q e o s b c →
        FramePoint Q e o f z a c) → Aligned Q e s → PowerSpace Q e o K e U' → U' x e →
      MotionGain Q e o V' U' a → retains V' U' → am_mul Q e o s a e) →
    (∃ H', exactGraph H' ∧ Coupling Q e o t K (OuterReading Q e o F' H') ∧
      Coupling Q e o t K (OuterReading Q e o G' H')) →
    retains T' G' →
    (∀ V', TableAction K V' → V' e e →
      (retains V' F' ↔ Equivalent V' (am_mul Q e o e)) ∧
      (retains V' G' ↔ Equivalent V' (am_mul Q e o e) ∨ Equivalent V' T')) := by
  intro cycle read exactGraph carries retains capture ex yes V' kv ve
  obtain ⟨H',good,low,high⟩ := ex
  obtain ⟨s,⟨_,_,prod⟩,carry⟩ := particle_line_motion w kc lp kv ve
  have rs := ad_axis w prod
  obtain ⟨fv,gv⟩ := particle_mixing_gains w first second rs carry
  have same : SameRow Q s e → Equivalent V' (am_mul Q e o e) := by
    intro se
    exact particle_shared_scalar w kc lp first second kv am_unit fv
      (fun x y a b xy xa yb => am_move w (gv _ _ _ _ xy xa yb) se am_refl am_refl)
  have keep : ∀ U', Coupling Q e o t K (OuterReading Q e o U' H') →
      Equivalent V' (am_mul Q e o e) → retains V' U' := by
    intro U' table eq
    have cube : hs_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩
    have act := (particle_center_suffices w kc lp two three cube eq).2.2
    exact ⟨H',H',good,good,fun x u y v xu yv z => table.2.2 V' kv act x y u v xu yv z⟩
  constructor
  · refine ⟨?_,keep _ low⟩
    intro matched
    have se := capture V' F' s e kv carry rs pf fx fv matched
    exact same (am_congr w (am_one_right w rs) se am_refl am_refl)
  constructor
  · intro matched
    have ss := capture V' G' s s kv carry rs pg gx gv matched
    rcases an_order_two w ss with es|sg
    · exact .inl (same (am_rev es))
    exact .inr (particle_factor_unique w kc lp pair kv kt fv gv ft gt am_refl (an_unique w sg neg))
  rintro (id|eq)
  · exact keep _ high id
  obtain ⟨U',W',u,v,move⟩ := yes
  exact ⟨U',W',u,v,fun x i y j xi yj z => move x i y j ((eq x i).mp xi) ((eq y j).mp yj) z⟩

#print axioms particle_mixing_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

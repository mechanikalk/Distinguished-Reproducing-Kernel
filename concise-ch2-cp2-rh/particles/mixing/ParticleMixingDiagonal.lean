import ParticleMixingRows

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

/-- The two spaces may be preserved separately. Requiring the same
    quadratic image on each row cuts the motions down to scalars. -/
theorem particle_mixing_rows (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G')
    (fx : F' x e) (gx : G' x e)
    (pa : PowerSpace Q e o K r A') (ea : A' e e) :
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
        H' e i → ¬ SameRow Q i o → carries T' F' H' F' C' → diagonal T') := by
  intro carries diagonal keeps joint T' kt
  have sol : rax_solution Q e K L := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have lt := (hs_same_group sol T').2.mp kt
  have pull : ∀ H', PowerSpace Q e o K r H' →
      ∃ D', PowerSpace Q e o K r D' ∧ SectionMove T' H' D' := by
    intro H' ph
    obtain ⟨D',pd,mv⟩ := particle_space_pull (particle_power_space w kc lp r)
      (hs_action_reverse kt) (hs_action_reverse lt) ph
    exact ⟨D',pd,fun {_ _} uv j => (mv _ _ j uv).symm⟩
  have stable : ∀ U' a, PowerSpace Q e o K e U' → NormAt Q e o a e →
      MotionGain Q e o T' U' a → keeps T' U' := by
    rintro U' a pu ⟨b,_,ab⟩ gain H' ph
    obtain ⟨D',pd,hd⟩ := pull H' ph
    exact ⟨_,particle_mixing_compensate w kc lp two three pu gain ab pd hd⟩
  refine ⟨?_,?_,fun _ _ _ ph pc ei ni hit =>
    particle_mixing_axes w kc lp two three first second pf fx kt ph pc ei ni hit⟩
  · constructor
    · intro kept
      obtain ⟨_,pc,hit⟩ := kept.1 A' pa
      exact particle_mixing_axes w kc lp two three first second pf fx kt pa pc ea (am_one_live w) hit
    rintro ⟨a,b,na,nb,ft,gt⟩
    exact ⟨stable _ _ pf na ft,stable _ _ pg nb gt⟩
  constructor
  · intro both
    obtain ⟨C',pc,left,right⟩ := both A' pa
    obtain ⟨a,b,na,nb,ft,gt⟩ :=
      particle_mixing_axes w kc lp two three first second pf fx kt pa pc ea (am_one_live w) left
    obtain ⟨u,xu⟩ := kt.total x
    obtain ⟨v,ev⟩ := kt.total e
    obtain ⟨s,fs⟩ := (particle_span w kc two three pf.1 u).1
    obtain ⟨l,gl⟩ := (particle_span w kc two three pg.1 u).1
    have ae := ft x u e s xu fx fs
    have be := gt x u e l xu gx gl
    have fa := particle_section_rows w kc pf.1 fs
      (am_congr w ae (am_one_right w (ad_axis w ae)) am_refl am_refl)
    have gb := particle_section_rows w kc pg.1 gl
      (am_congr w be (am_one_right w (ad_axis w be)) am_refl am_refl)
    obtain ⟨one,_⟩ := particle_shared_gain w kc two three pf pf pa pc xu ev fx fa ea (am_one_live w) left
    obtain ⟨two',_⟩ := particle_shared_gain w kc two three pg pg pa pc xu ev gx gb ea (am_one_live w) right
    obtain ⟨c,vc,ac⟩ := (one ev e).mp ea
    obtain ⟨d,vd,bd⟩ := (two' ev e).mp ea
    have nc : ¬ SameRow Q c o := fun co => am_one_live w ((am_zero w ac).mpr (.inr co))
    have ba := particle_action_cancel w nc
      (am_move w bd am_refl (particle_section_single w kc two three pc.1 vd vc) am_refl) ac
    exact ⟨a,na,particle_shared_scalar w kc lp first second kt (ad_axis w ae) ft
      (fun i j m n ij im jn => am_move w (gt _ _ _ _ ij im jn) ba am_refl am_refl)⟩
  rintro ⟨s,⟨b,_,sb⟩,scalar⟩ H' ph
  obtain ⟨D',pd,hd⟩ := pull H' ph
  have power := rpow_one w (ad_axis w sb)
  have f := particle_joint_scalar_gain w kc two three scalar pf power
  have g := particle_joint_scalar_gain w kc two three scalar pg power
  obtain ⟨pc,left⟩ := particle_mixing_compensate w kc lp two three pf f sb pd hd
  exact ⟨_,pc,left,(particle_mixing_compensate w kc lp two three pg g sb pd hd).2⟩

#print axioms particle_mixing_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

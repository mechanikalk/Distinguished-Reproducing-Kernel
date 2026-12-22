import ParticleRephaseLength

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

theorem particle_rephase_cancel (w : rw_marked Q e o f M D₀ P)
    (ri : Aligned Q e i) (rk : Aligned Q e k)
    (ns : ¬ SameRow Q s o) (si : am_mul Q e o s i a) (sk : am_mul Q e o s k b)
    (ap : NormAt Q e o a p) (bp : NormAt Q e o b p) :
    ∃ p, NormAt Q e o i p ∧ NormAt Q e o k p := by
  obtain ⟨n,sn⟩ := scalar_norm w (ad_axis w si)
  obtain ⟨u,iu⟩ := scalar_norm w ri
  obtain ⟨v,kv⟩ := scalar_norm w rk
  have nn : ¬ SameRow Q n o := fun h => ns ((norm_zero w sn).mp h)
  have vu := (am_cancel w nn (norm_mul w sn kv sk bp) (norm_mul w sn iu si ap)).mpr am_refl
  obtain ⟨c,kc,mul⟩ := kv
  exact ⟨u,iu,c,kc,am_move w mul am_refl am_refl vu⟩

/-- Any live rescaling giving a compact action forces the endpoint
    norms to agree. Neither mean nor exchange nor closure is needed. -/
theorem particle_rephase_balance (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o)
    (ph : PowerSpace Q e o K r H') (ei : H' e i) (fk : H' f k)
    (act : ∃ s, Aligned Q e s ∧ ¬ SameRow Q s o ∧
      TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))) :
    ∃ p, NormAt Q e o i p ∧ NormAt Q e o k p := by
  obtain ⟨s,rs,ns,ck⟩ := act
  have basis := particle_primitive_basis w
  have ps := (particle_power_space w kc lp r).2.1.1 s _ rs ph
  obtain ⟨u,eu⟩ := ck.total e
  obtain ⟨v,fv⟩ := ck.total f
  obtain ⟨a,si,_⟩ := am_total w rs i
  obtain ⟨b,sk,_⟩ := am_total w rs k
  obtain ⟨_,ra,ue⟩ := particle_closure_diagonal w kc two three ps eu ⟨i,ei,si⟩
  obtain ⟨_,rb,vf⟩ := particle_closure_diagonal w kc two three ps fv ⟨k,fk,sk⟩
  obtain ⟨_,uf⟩ := wa_total w u f
  have ve := particle_closure_polar w kc two three ps eu fv uf
  have uu := (hs_action_linear w kc lp ck).1 eu eu basis.2.1
  have vv := (hs_action_linear w kc lp ck).1 fv fv basis.2.2.1
  obtain ⟨_,left,right⟩ := particle_rephase_length w neg uu vv uf ve ue vf
  have ri := particle_section_aligned w kc ph.1 ei
  have rk := particle_section_aligned w kc ph.1 fk
  obtain ⟨_,na,nb⟩ := particle_rephase_cancel w (am_closed w si ri) (am_closed w sk rk)
    (ri_two_live w two) ra rb left right
  exact particle_rephase_cancel w ri rk ns si sk na nb

#print axioms particle_rephase_cancel
#print axioms particle_rephase_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

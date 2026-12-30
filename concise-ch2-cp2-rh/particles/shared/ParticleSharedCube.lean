import ParticleMeanReturn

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

/-- For nonzero input, equality of cubes detects precisely those
    changes of scalar whose own cube returns the unit. -/
theorem particle_shared_ratio (w : rw_marked Q e o f M D₀ P)
    (ri : Aligned Q e i) (ni : ¬ SameRow Q i o) (si : am_mul Q e o s i k) :
    (∃ q, hs_cube Q e o i q ∧ hs_cube Q e o k q) ↔ hs_cube Q e o s e := by
  have rs := ad_axis w si
  constructor
  · rintro ⟨q,iq,l,kk,kl⟩
    obtain ⟨u,ss,_⟩ := am_total w rs s
    obtain ⟨p,su,_⟩ := am_total w rs u
    obtain ⟨v,pq,_⟩ := am_total w (am_closed w su (am_closed w ss rs)) q
    obtain ⟨d,kk',kd⟩ := hs_cube_product w ⟨u,ss,su⟩ iq si pq
    have vq := am_congr w kd kl am_refl (am_congr w kk' kk am_refl am_refl)
    have nq : ¬ SameRow Q q o := fun qo => ni ((hs_cube_zero w iq).mp qo)
    have pe := particle_action_cancel w nq (am_move w pq am_refl am_refl vq) am_one_left
    exact ⟨u,ss,am_move w su am_refl am_refl pe⟩
  intro cube
  obtain ⟨l,ii,_⟩ := am_total w ri i
  obtain ⟨q,il,_⟩ := am_total w ri l
  have iq : hs_cube Q e o i q := ⟨l,ii,il⟩
  exact ⟨q,iq,hs_cube_product w cube iq si am_one_left⟩

/-- Test an arbitrary scalar against all three readings together. -/
theorem particle_shared_three (w : rw_marked Q e o f M D₀ P)
    (roots : ∀ s, hs_cube Q e o s e ↔ SameRow Q s e ∨ SameRow Q s m ∨ SameRow Q s n)
    (mm : am_mul Q e o m m n)
    (mi : am_mul Q e o m i c) (mc : am_mul Q e o m c h)
    (ni : ¬ SameRow Q i o) (ri : Aligned Q e i) (rk : Aligned Q e k) :
    (∃ q, hs_cube Q e o i q ∧ hs_cube Q e o k q) ↔
      SameRow Q i k ∨ SameRow Q c k ∨ SameRow Q h k := by
  obtain ⟨s,si⟩ := ap_divide w ri rk ni
  have nh := am_compose w mm mi mc
  refine (particle_shared_ratio w ri ni si).trans ((roots s).trans ?_)
  constructor
  · rintro (se|sm|sn)
    · exact .inl (am_congr w am_one_left si (am_rev se) am_refl)
    · exact .inr (.inl (am_congr w mi si (am_rev sm) am_refl))
    exact .inr (.inr (am_congr w nh si (am_rev sn) am_refl))
  rintro (ik|ck|hk)
  · exact .inl (particle_action_cancel w ni si (am_move w am_one_left am_refl am_refl ik))
  · exact .inr (.inl (particle_action_cancel w ni si (am_move w mi am_refl am_refl ck)))
  exact .inr (.inr (particle_action_cancel w ni si (am_move w nh am_refl am_refl hk)))

#print axioms particle_shared_ratio
#print axioms particle_shared_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import ParticleTurnsReturn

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

/-- The same signed area comparison transports a three-map
    multiplication equation in either direction. -/
theorem particle_rephase_carry (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ck : TableAction K U')
    (area : ∀ x y u v a, U' x u → U' y v → wa Q e f o x y a → wa Q e f o u v a)
    (ah : SectionMove U' A' H') (bi : SectionMove U' B' I') (cj : SectionMove U' C' J')
    (rule : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
      AreaOutput Q e o f J' x p) :
    ∀ x u p, AreaOutput Q e o f B' x u → AreaOutput Q e o f A' u p →
      AreaOutput Q e o f C' x p := by
  intro x u p xu up
  obtain ⟨y,xy⟩ := ck.total x
  obtain ⟨v,uv⟩ := ck.total u
  obtain ⟨q,pq⟩ := ck.total p
  have rev := hs_action_reverse ck
  have inv : ∀ x y, U' x y ↔ Reverse U' y x := fun _ _ => Iff.rfl
  have yv := particle_closure_move w kc lp ck rev inv area bi xy uv xu
  have vq := particle_closure_move w kc lp ck rev inv area ah uv pq up
  have back : ∀ x y u v a, Reverse U' x u → Reverse U' y v → wa Q e f o x y a → wa Q e f o u v a := by
    intro i j m n a im jn ij
    obtain ⟨b,mn⟩ := wa_total w m n
    exact wa_compat w mn am_refl am_refl (wa_unique w (area m n i j b im jn mn) ij)
  have jc : SectionMove (Reverse U') J' C' := fun {_ _} vu a => (cj vu a).symm
  exact particle_closure_move w kc lp rev ck (fun _ _ => Iff.rfl) back jc xy pq (rule y v q yv vq)

theorem particle_rephase_closed (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ck : TableAction K U') (cl : TableAction L U')
    (area : ∀ x y u v a, U' x u → U' y v → wa Q e f o x y a → wa Q e f o u v a)
    (ah : SectionMove U' A' H') (bi : SectionMove U' B' I')
    (closed : ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) :
    ∃ D', PowerSpace Q e o K r D' ∧
      ∀ x u p, AreaOutput Q e o f B' x u → AreaOutput Q e o f A' u p →
        AreaOutput Q e o f D' x p := by
  obtain ⟨D',pd,rule⟩ := closed
  obtain ⟨C',pc,pull⟩ := particle_space_pull (particle_power_space w kc lp r) ck cl pd
  have cd : SectionMove U' C' D' := fun {_ _} xy z => pull _ _ z xy
  exact ⟨C',pc,particle_rephase_carry w kc lp ck area ah bi cd rule⟩

theorem particle_rephase_action (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ck : TableAction K U')
    (area : ∀ x y u v a, U' x u → U' y v → wa Q e f o x y a → wa Q e f o u v a)
    (pa : PowerSpace Q e o K r A') (ah : SectionMove U' A' H') (rs : Aligned Q e s)
    (act : TableAction K (AreaOutput Q e o f (SectionScale Q e o s H'))) :
    TableAction K (AreaOutput Q e o f (SectionScale Q e o s A')) ∧
    TableAction L (AreaOutput Q e o f (SectionScale Q e o s A')) := by
  have psa := (particle_power_space w kc lp r).2.1.1 s _ rs pa
  exact particle_turns_cycle w kc lp two three ck (hs_action_reverse ck)
    (fun _ _ => Iff.rfl) area psa
    (section_scale (F:=A') (G:=H') (R:=U') (a:=s) ah) act

#print axioms particle_rephase_carry
#print axioms particle_rephase_closed
#print axioms particle_rephase_action
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

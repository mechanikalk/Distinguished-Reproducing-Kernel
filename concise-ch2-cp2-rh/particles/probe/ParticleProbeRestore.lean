import ParticleProbeTransport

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

/-- Every live second reading can be seen from the old frame.
    Reindexing the full observation restores both original ratios. -/
theorem particle_probe_restore (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kt : TableAction K T')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (back : ∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v))
    (wf : SectionMove T' W' F') (zg : SectionMove T' Z' G') :
    let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
      ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q
    (∀ H', PowerSpace Q e o K r H' → (∃ y z, H' y z ∧ ¬ SameRow Q z o) →
      (∀ q, measure F' R' S' (OuterReading Q e o F' H') q ↔ SameRow Q q l) ∧
      (∀ q, measure F' R' S' (OuterReading Q e o G' H') q ↔ SameRow Q q p)) →
    ∀ D', PowerSpace Q e o K r D' → (∃ x z, D' x z ∧ ¬ SameRow Q z o) →
      ∃ H', PowerSpace Q e o K r H' ∧ SectionMove T' D' H' ∧
        (∀ x y u v, T' x u → T' y v → ∀ z,
          (OuterReading Q e o W' D' x y z ↔ OuterReading Q e o F' H' u v z) ∧
          (OuterReading Q e o Z' D' x y z ↔ OuterReading Q e o G' H' u v z)) ∧
        (∀ q, measure W' U' V' (OuterReading Q e o W' D') q ↔ SameRow Q q l) ∧
        (∀ q, measure W' U' V' (OuterReading Q e o Z' D') q ↔ SameRow Q q p) := by
  intro measure original D' pd
  rintro ⟨x,a,xa,na⟩
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have lt := (hs_same_group sol _).2.mp kt
  obtain ⟨H',ph,move⟩ := particle_space_pull (particle_power_space w kc lp r)
    (hs_action_reverse kt) (hs_action_reverse lt) pd
  have dh : SectionMove T' D' H' := fun {x u} xu z => (move u x z xu).symm
  obtain ⟨u,xu⟩ := kt.total x
  obtain ⟨lo,hi⟩ := original _ ph ⟨u,a,(dh xu a).mp xa,na⟩
  have left := particle_probe_table (Q:=Q) (e:=e) (o:=o)
    (T':=T') (W':=W') (F':=F') (D':=D') (H':=H') wf dh
  have right := particle_probe_table (Q:=Q) (e:=e) (o:=o)
    (T':=T') (W':=Z') (F':=G') (D':=D') (H':=H') zg dh
  refine ⟨H',ph,dh,fun x y u v xu yv z => ⟨left x y u v xu yv z,right x y u v xu yv z⟩,?_,?_⟩
  · exact fun q => (particle_probe_transport w kc lp kt pass back wf left q).trans (lo q)
  exact fun q => (particle_probe_transport w kc lp kt pass back wf right q).trans (hi q)

#print axioms particle_probe_restore
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

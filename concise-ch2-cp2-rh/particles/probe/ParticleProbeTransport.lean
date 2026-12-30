import ParticleCovarianceReturn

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

/-- A common response can be transported without demanding any
    weights or a prescribed degree of the product. -/
theorem particle_probe_pull (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kt : TableAction K T')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (back : ∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v))
    (wf : SectionMove T' W' F')
    (both : ∀ x y u v, T' x u → T' y v → ∀ z, Ψ x y z ↔ Φ u v z) (q : X) :
    let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
      ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q
    measure F' R' S' Φ q → measure W' U' V' Ψ q := by
  intro measure known y
  obtain ⟨v,yv⟩ := kt.total y
  obtain ⟨C',prod,gain⟩ := known v
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have pull : ∃ D', SectionMove T' D' C' := by
    obtain ⟨j,_,_,_,mode,_⟩ := gain
    obtain ⟨D',_,move⟩ := particle_space_pull (particle_power_space w kc lp j)
      kt ((hs_same_group sol _).2.mp kt) mode.1
    exact ⟨D',fun {x u} xu z => move x u z xu⟩
  obtain ⟨D',dc⟩ := pull
  refine ⟨D',?_,(particle_covariance_census w kc lp kt pass back dc q).mpr gain⟩
  intro x a b c xa xb xc
  obtain ⟨u,xu⟩ := kt.total x
  exact prod _ a b c ((wf xu a).mp xa) ((both _ _ _ _ xu yv b).mp xb) ((dc xu c).mp xc)

/-- Move the two inputs, reference and motions together. Every
    candidate value survives in both directions. -/
theorem particle_probe_transport (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kt : TableAction K T')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (back : ∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v))
    (wf : SectionMove T' W' F')
    (both : ∀ x y u v, T' x u → T' y v → ∀ z, Ψ x y z ↔ Φ u v z) (q : X) :
    let measure := fun (F' R' S' : X → X → Prop) (Φ : X → X → X → Prop) (q : X) =>
      ∀ y, ∃ C', SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
        CensusGain Q e o K R' S' C' q
    measure W' U' V' Ψ q ↔ measure F' R' S' Φ q := by
  intro measure
  refine ⟨?_,particle_probe_pull w kc lp kt pass back wf both q⟩
  exact particle_probe_pull w kc lp (hs_action_reverse kt)
    (fun u v x y xu yv => (pass x y u v xu yv).symm)
    (fun u v x y xu yv => (back x y u v xu yv).symm)
    (fun {_ _} xu z => (wf xu z).symm)
    (fun u v x y xu yv z => (both x y u v xu yv z).symm) q

/-- Independent pullbacks of the two factors reproduce the entire table. -/
theorem particle_probe_table (wf : SectionMove T' W' F') (dh : SectionMove T' D' H') :
    ∀ x y u v, T' x u → T' y v → ∀ z,
      OuterReading Q e o W' D' x y z ↔ OuterReading Q e o F' H' u v z := by
  intro x y u v xu yv z
  constructor
  · rintro ⟨a,b,xa,yb,ab⟩
    exact ⟨a,b,(wf xu a).mp xa,(dh yv b).mp yb,ab⟩
  rintro ⟨a,b,ua,vb,ab⟩
  exact ⟨a,b,(wf xu a).mpr ua,(dh yv b).mpr vb,ab⟩

#print axioms particle_probe_pull
#print axioms particle_probe_transport
#print axioms particle_probe_table
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

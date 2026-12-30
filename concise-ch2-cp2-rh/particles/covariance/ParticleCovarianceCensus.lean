import ParticleCovarianceChange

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

/-- Reindex the motion, its mate and the measured graph together.
    Both the joint numerator and the census survive in both directions. -/
theorem particle_covariance_census (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kt : TableAction K T')
    (pass : ∀ x y u v, T' x u → T' y v → (U' x y ↔ R' u v))
    (back : ∀ x y u v, T' x u → T' y v → (V' x y ↔ S' u v))
    (ah : SectionMove T' A' H') (q : X) :
    CensusGain Q e o K U' V' A' q ↔ CensusGain Q e o K R' S' H' q := by
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D₀,P,w,kc,lp⟩)
  have lt := (hs_same_group sol _).2.mp kt
  constructor
  · rintro ⟨j,m,c,h,⟨pa,tr⟩,count,mq⟩
    have ph := (particle_power_space w kc lp j).2.2.2 _ _ _ kt lt pa ah
    refine ⟨j,m,c,h,⟨ph,?_⟩,count,mq⟩
    intro u v l a b c d uv ul ua vb lc bc
    obtain ⟨x,xu⟩ := kt.onto u
    obtain ⟨y,yv⟩ := kt.onto v
    obtain ⟨z,zl⟩ := kt.onto l
    exact tr _ _ _ _ _ _ _ ((pass _ _ _ _ xu yv).mpr uv) ((back _ _ _ _ xu zl).mpr ul)
      ((ah xu a).mpr ua) ((ah yv b).mpr vb) ((ah zl c).mpr lc) bc
  rintro ⟨j,m,c,h,⟨ph,tr⟩,count,mq⟩
  have pa := (particle_power_space w kc lp j).2.2.2 _ _ A' (hs_action_reverse kt)
    (hs_action_reverse lt) ph (fun {_ _} xy z => (ah xy z).symm)
  refine ⟨j,m,c,h,⟨pa,?_⟩,count,mq⟩
  intro x y z a b c d xy xz xa yb zc bc
  obtain ⟨u,xu⟩ := kt.total x
  obtain ⟨v,yv⟩ := kt.total y
  obtain ⟨l,zl⟩ := kt.total z
  exact tr _ _ _ _ _ _ _ ((pass _ _ _ _ xu yv).mp xy) ((back _ _ _ _ xu zl).mp xz)
    ((ah xu a).mp xa) ((ah yv b).mp yb) ((ah zl c).mp zc) bc

#print axioms particle_covariance_census
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

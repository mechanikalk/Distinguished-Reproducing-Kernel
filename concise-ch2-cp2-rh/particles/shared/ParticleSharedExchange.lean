import ParticleSharedDirect
import ParticleSharedMirror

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

/-- Move the source by the exchange first, then use the same test
    on the remaining motion. Both implications are pointwise. -/
theorem particle_shared_exchange
    (kw : TableAction K W') (fa : SectionMove W' F' A') (hu : SectionMove W' H' U') :
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    carries T' F' H' G' C' ↔ carries (Chain (Reverse W') T') A' U' G' C' := by
  intro carries
  have change : ∀ x u y v, W' x u → W' y v → ∀ z,
      OuterReading Q e o F' H' x y z ↔ OuterReading Q e o A' U' u v z := by
    intro x u y v xu yv z
    constructor
    · rintro ⟨a,b,xa,yb,ab⟩
      exact ⟨a,b,(fa xu a).mp xa,(hu yv b).mp yb,ab⟩
    rintro ⟨a,b,ua,vb,ab⟩
    exact ⟨a,b,(fa xu a).mpr ua,(hu yv b).mpr vb,ab⟩
  constructor
  · rintro move p u q v ⟨x,xp,xu⟩ ⟨y,yq,yv⟩ z
    exact (change x p y q xp yq z).symm.trans (move x u y v xu yv z)
  intro move x u y v xu yv z
  obtain ⟨p,xp⟩ := kw.total x
  obtain ⟨q,yq⟩ := kw.total y
  exact (change x p y q xp yq z).trans (move p u q v ⟨x,xp,xu⟩ ⟨y,yq,yv⟩ z)

/-- Joint classification in either order. No agreement between the
    two target quadratics or prior action on the labels is required. -/
theorem particle_shared_pair (kw : TableAction K W')
    (swap : ∀ x y, W' x y → ∀ b, (F' x b ↔ G' y b) ∧ (G' x b ↔ F' y b))
    (Q : X → X → Prop) (e o f r t x y z Z : X) (R' : X → X → Prop) :
    let cycle := fun (H' I' J' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ PowerSpace Q e o K r I' ∧ PowerSpace Q e o K r J' ∧
      SectionMove R' I' H' ∧ SectionMove R' J' I' ∧ SectionMove R' H' J'
    let read := fun (H' I' J' : X → X → Prop) =>
      TableAction K (AreaOutput Q e o f H') ∧
      ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p → AreaOutput Q e o f J' x p
    let exactGraph := fun (H' : X → X → Prop) => ∃ I' J', cycle H' I' J' ∧ read H' I' J'
    let live := fun (H' : X → X → Prop) =>
      PowerSpace Q e o K r H' ∧ (∃ i, H' e i ∧ ¬ SameRow Q i o) ∧
      ∃ j, CyclicMean Q e o t x y z H' j ∧ am_mul Q e o j Z e
    let mirror := fun (H' C' : X → X → Prop) =>
      ∃ i k, H' e i ∧ C' e k ∧ am_star Q e o i k
    let carries := fun (T' U' H' V' C' : X → X → Prop) =>
      ∀ x u y v, T' x u → T' y v → ∀ z,
        OuterReading Q e o U' H' x y z ↔ OuterReading Q e o V' C' u v z
    let fixed := fun (T' : X → X → Prop) => ∃ s, hs_cube Q e o s e ∧ Equivalent T' (am_mul Q e o s)
    (∀ H', exactGraph H' → live H' ∧ (∃ U', exactGraph U' ∧ SectionMove W' H' U') ∧
      ∀ C', exactGraph C' → (SectionMove W' H' C' ↔ mirror H' C')) →
    (∀ T' H' C' D', TableAction K T' → live H' → live C' → live D' →
      (carries T' F' H' F' C' ∧ carries T' G' H' G' D' ↔
        fixed T' ∧ Equivalent H' C' ∧ Equivalent H' D')) →
    (∀ T' H' C' D', TableAction K T' → exactGraph H' → exactGraph C' → exactGraph D' →
      (carries T' F' H' F' C' ∧ carries T' G' H' G' D' ↔
        fixed T' ∧ Equivalent H' C' ∧ Equivalent H' D')) ∧
    (∀ T' H' C' D', TableAction K T' → exactGraph H' → exactGraph C' → exactGraph D' →
      (carries T' F' H' G' C' ∧ carries T' G' H' F' D' ↔
        fixed (Chain (Reverse W') T') ∧ mirror H' C' ∧ mirror H' D')) := by
  intro cycle read exactGraph live mirror carries fixed reflect direct
  refine ⟨fun T' H' C' D' kt h c d =>
    direct T' H' C' D' kt (reflect H' h).1 (reflect C' c).1 (reflect D' d).1,?_⟩
  intro T' H' C' D' kt h c d
  obtain ⟨_,⟨U',u,hu⟩,test⟩ := reflect H' h
  have fg : SectionMove W' F' G' := fun {_ _} xy a => (swap _ _ xy a).1
  have gf : SectionMove W' G' F' := fun {_ _} xy a => (swap _ _ xy a).2
  have left := particle_shared_exchange (Q:=Q) (e:=e) (o:=o) (T':=T') (G':=G') (C':=C') kw fg hu
  have right := particle_shared_exchange (Q:=Q) (e:=e) (o:=o) (T':=T') (G':=F') (C':=D') kw gf hu
  have step := direct _ U' D' C' (action_chain (hs_action_reverse kw) kt)
    (reflect U' u).1 (reflect D' d).1 (reflect C' c).1
  have both : ∀ V', exactGraph V' → (Equivalent U' V' ↔ mirror H' V') := by
    intro V' hv
    refine Iff.trans ?_ (test V' hv)
    constructor
    · intro eq p q pq a
      exact (hu pq a).trans (eq q a)
    intro mv q a
    obtain ⟨p,pq⟩ := kw.onto q
    exact (hu pq a).symm.trans (mv pq a)
  constructor
  · rintro ⟨l,r⟩
    obtain ⟨sc,ud,uc⟩ := step.mp ⟨right.mp r,left.mp l⟩
    exact ⟨sc,(both _ c).mp uc,(both _ d).mp ud⟩
  rintro ⟨sc,hc,hd⟩
  obtain ⟨r,l⟩ := step.mpr ⟨sc,(both _ d).mpr hd,(both _ c).mpr hc⟩
  exact ⟨left.mpr l,right.mpr r⟩

#print axioms particle_shared_exchange
#print axioms particle_shared_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

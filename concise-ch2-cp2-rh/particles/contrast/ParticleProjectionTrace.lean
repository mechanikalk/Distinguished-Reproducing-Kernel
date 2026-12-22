import ParticleGradingReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {𝓣 : (X → X → Prop) → (X → X → Prop) → Prop}

/-- Measure a gain on a live section and count the distinct projection
    reports at its order. The pair count is retained only as a witness. -/
def ProjectionReading (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (𝓣 : (X → X → Prop) → (X → X → Prop) → Prop) (j m z : X) : Prop :=
  ∃ F' x y c, PowerSpace Q e o K j F' ∧ F' x y ∧ ¬ SameRow Q y o ∧
    ProjectionCensus Q e o j m c ∧ OperatorGain Q e o 𝓣 z F'

/-- Sum the gains with one contribution for each distinct projection
    report in each of the attained orders. -/
def ProjectionTrace (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) (r t : X)
    (𝓣 : (X → X → Prop) → (X → X → Prop) → Prop) (z : X) : Prop :=
  ∃ A B C D I J N W,
    ProjectionReading Q e o K 𝓣 o A I ∧ ProjectionReading Q e o K 𝓣 e B J ∧
    ProjectionReading Q e o K 𝓣 r C N ∧ ProjectionReading Q e o K 𝓣 t D W ∧
    Blend Q e o A B C D I J N W z

/-- For a shared operator the observed trace agrees with the blend of
    its four coefficients. A live value determines each gain, and the
    thermal census determines its multiplicity independently. -/
theorem particle_projection_trace (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (ri : Aligned Q e I) (rj : Aligned Q e J) (rn : Aligned Q e N) (rw : Aligned Q e W)
    (op : SharedOperator Q e o K L 𝓣)
    (weights : ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K I J N W F' G') :
    ProjectionTrace Q e o K r t 𝓣 z ↔ Blend Q e o e r t k I J N W z := by
  have read : ∀ j m b, SectionOrder Q e o K j → rc_count Q e o j → IntrinsicSum Q e j m →
      (∀ F' G' x y z, WeightedSections Q e o K I J N W F' G' → F' x y → G' x z →
        SectionPower Q e o F' j → am_mul Q e o b y z) →
      ProjectionReading Q e o K 𝓣 j m b ∧
      ∀ h u, ProjectionReading Q e o K 𝓣 j h u → SameRow Q h m ∧ SameRow Q u b := by
    intro j m b order cj ej scalar
    obtain ⟨c,mm,_⟩ := am_total w (am_star_axis w (rc_self w (rc_succ cj (an_swap w ej)))) m
    constructor
    · obtain ⟨F',sec,⟨x,y,fy,ny⟩,power⟩ := order
      obtain ⟨G',fg⟩ := op.1 F' sec
      exact ⟨F',x,y,c,⟨sec,power⟩,fy,ny,(thermal_census_shape w cj ej mm).mpr ⟨am_refl,am_refl⟩,
        G',fg,fun x y z fy gz => scalar F' G' x y z ((weights _ _).mp fg) fy gz power⟩
    rintro h u ⟨F',x,y,_,space,fy,ny,census,G',fg,gain⟩
    have graph := (weights _ _).mp fg
    obtain ⟨v,gv⟩ := (particle_span w kc two three graph.2.1 x).1
    exact ⟨((thermal_census_shape w cj ej mm).mp census).1,
      particle_action_cancel w ny (gain x y v fy gv) (scalar F' G' x y v graph fy gv space.2)⟩
  have spectrum := fun j => (particle_spectrum (j:=j) w kc two three).mpr
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have cr := rc_succ (count_one w) two
  have a := read o e I (spectrum o (.inl am_refl)) (rc_null am_refl) (zero e).2
    (fun _ _ _ _ _ g y z => (particle_weighted_scalar w kc lp two three ri rj rn rw g y z).1)
  have b := read e r J (spectrum e (.inr (.inl am_refl))) (count_one w) two
    (fun _ _ _ _ _ g y z => (particle_weighted_scalar w kc lp two three ri rj rn rw g y z).2.1)
  have c := read r t N (spectrum r (.inr (.inr (.inl am_refl)))) cr (an_swap w three)
    (fun _ _ _ _ _ g y z => (particle_weighted_scalar w kc lp two three ri rj rn rw g y z).2.2.1)
  have d := read t k W (spectrum t (.inr (.inr (.inr am_refl)))) (rc_succ cr three) (an_swap w four)
    (fun _ _ _ _ _ g y z => (particle_weighted_scalar w kc lp two three ri rj rn rw g y z).2.2.2)
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,first,second,third,last,blend⟩
    obtain ⟨ma,ia⟩ := a.2 _ _ first
    obtain ⟨mb,jb⟩ := b.2 _ _ second
    obtain ⟨mc,nc⟩ := c.2 _ _ third
    obtain ⟨md,wd⟩ := d.2 _ _ last
    exact particle_blend_weights w (particle_blend_move w blend ⟨ia,jb,nc,wd⟩) ma mb mc md am_refl
  exact fun blend => ⟨e,r,t,k,I,J,N,W,a.1,b.1,c.1,d.1,blend⟩

#print axioms ProjectionReading
#print axioms ProjectionTrace
#print axioms particle_projection_trace

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

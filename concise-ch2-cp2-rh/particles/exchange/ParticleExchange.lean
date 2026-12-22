import ParticleBalance

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b c u d I J N W : X}
variable {U₁ D₁ U₂ D₂ U₃ D₃ V₁ H₁ V₂ H₂ V₃ H₃ : X}
variable {A₁ E₁ F₁ G₁ A₂ E₂ F₂ G₂ A₃ E₃ F₃ G₃ : X}

/-- At each report, add the directed gaps to its immediate neighbors.
    The two end reports each have a single neighbor. -/
def ExchangeAction (Q : X → X → Prop) (e o U₁ D₁ U₂ D₂ U₃ D₃ I J N W A E F G : X) : Prop :=
  ExchangeGap Q e o U₁ I J A ∧
  (∃ x y, ExchangeGap Q e o D₁ J I x ∧ ExchangeGap Q e o U₂ J N y ∧ IntrinsicSum Q x y E) ∧
  (∃ x y, ExchangeGap Q e o D₂ N J x ∧ ExchangeGap Q e o U₃ N W y ∧ IntrinsicSum Q x y F) ∧
  ExchangeGap Q e o D₃ W N G

theorem particle_exchange_middle (w : rw_marked Q e o f M D₀ P)
    (rd : Aligned Q e d) (ru : Aligned Q e u)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) :
    ∃ z, Aligned Q e z ∧ ∀ v,
      (∃ x y, ExchangeGap Q e o d b a x ∧ ExchangeGap Q e o u b c y ∧ IntrinsicSum Q x y v) ↔
        SameRow Q v z := by
  obtain ⟨x,dx,rx,left⟩ := particle_gap w rd rb ra
  obtain ⟨y,uy,ry,right⟩ := particle_gap w ru rb rc
  obtain ⟨z,xy⟩ := (an_group w).reversible.toProbeSum.total x y
  refine ⟨z,an_sum_axis w rx ry xy,?_⟩
  intro v
  constructor
  · rintro ⟨p,q,dp,uq,pq⟩
    exact (an_group w).single ((ag_rows w ((left p).mp dp) ((right q).mp uq) am_refl).mp pq) xy
  exact fun vz => ⟨x,y,dx,uy,(ag_rows w am_refl am_refl vz).mpr xy⟩

/-- For any six directed weights the four responses exist and are
    unique up to agreement of rows. All representatives work. -/
theorem particle_exchange (w : rw_marked Q e o f M D₀ P)
    (ru₁ : Aligned Q e U₁) (rd₁ : Aligned Q e D₁) (ru₂ : Aligned Q e U₂)
    (rd₂ : Aligned Q e D₂) (ru₃ : Aligned Q e U₃) (rd₃ : Aligned Q e D₃)
    (ri : Aligned Q e I) (rj : Aligned Q e J) (rn : Aligned Q e N) (rw : Aligned Q e W) :
    ∃ A E F G, ExchangeAction Q e o U₁ D₁ U₂ D₂ U₃ D₃ I J N W A E F G ∧
      Aligned Q e A ∧ Aligned Q e E ∧ Aligned Q e F ∧ Aligned Q e G ∧
      ∀ a b c d, ExchangeAction Q e o U₁ D₁ U₂ D₂ U₃ D₃ I J N W a b c d ↔
        SameRow Q a A ∧ SameRow Q b E ∧ SameRow Q c F ∧ SameRow Q d G := by
  obtain ⟨A,first,rA,one⟩ := particle_gap w ru₁ ri rj
  obtain ⟨E,rE,two⟩ := particle_exchange_middle w rd₁ ru₂ ri rj rn
  obtain ⟨F,rF,three⟩ := particle_exchange_middle w rd₂ ru₃ rj rn rw
  obtain ⟨G,last,rG,four⟩ := particle_gap w rd₃ rw rn
  refine ⟨A,E,F,G,⟨first,(two E).mpr am_refl,(three F).mpr am_refl,last⟩,rA,rE,rF,rG,?_⟩
  intro a b c d
  constructor
  · rintro ⟨ha,hb,hc,hd⟩
    exact ⟨(one a).mp ha,(two b).mp hb,(three c).mp hc,(four d).mp hd⟩
  rintro ⟨ha,hb,hc,hd⟩
  exact ⟨(one a).mpr ha,(two b).mpr hb,(three c).mpr hc,(four d).mpr hd⟩

/-- A unit step isolates the two directed weights at its boundary.
    Its left response reads the forward weight and its right response
    reads the additive inverse of the backward weight. -/
theorem particle_exchange_steps (w : rw_marked Q e o f M D₀ P)
    (first : ExchangeAction Q e o U₁ D₁ U₂ D₂ U₃ D₃ e o o o A₁ E₁ F₁ G₁)
    (second : ExchangeAction Q e o U₁ D₁ U₂ D₂ U₃ D₃ e e o o A₂ E₂ F₂ G₂)
    (third : ExchangeAction Q e o U₁ D₁ U₂ D₂ U₃ D₃ e e e o A₃ E₃ F₃ G₃) :
    SameRow Q U₁ A₁ ∧ IntrinsicSum Q D₁ E₁ o ∧ SameRow Q U₂ E₂ ∧
    IntrinsicSum Q D₂ F₂ o ∧ SameRow Q U₃ F₃ ∧ IntrinsicSum Q D₃ G₃ o := by
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  have flat : ∀ {v t z}, ExchangeGap Q e o v t t z → SameRow Q z o := by
    rintro v t z ⟨j,tj,vj⟩
    exact (am_zero w vj).mpr (.inr (law.cancel tj (zero t).2 am_refl))
  have up : ∀ {v z}, ExchangeGap Q e o v e o z → SameRow Q v z := by
    rintro v z ⟨j,oj,vj⟩
    exact am_congr w (am_one_right w (ad_axis w vj)) vj am_refl (law.cancel (zero e).1 oj am_refl)
  have down : ∀ {v z}, ExchangeGap Q e o v o e z → IntrinsicSum Q v z o := by
    rintro v z ⟨j,ej,vj⟩
    have rv := ad_axis w vj
    exact ag_distrib w ej (am_one_right w rv) vj (am_zero_right w rv)
  obtain ⟨_,_,dx,uy,xy⟩ := first.2.1
  obtain ⟨_,_,dr,us,rs⟩ := second.2.1
  obtain ⟨_,_,dp,uq,pq⟩ := second.2.2.1
  obtain ⟨_,_,di,uj,ij⟩ := third.2.2.1
  have xE := (rc_add_zero w (flat uy)).mp xy
  have sE := (rc_add_zero w (flat dr)).mp (an_swap w rs)
  have pF := (rc_add_zero w (flat uq)).mp pq
  have jF := (rc_add_zero w (flat di)).mp (an_swap w ij)
  exact ⟨up first.1,(ag_rows w am_refl xE am_refl).mp (down dx),am_trans (up us) sE,
    (ag_rows w am_refl pF am_refl).mp (down dp),am_trans (up uj) jF,down third.2.2.2⟩

/-- Common responses to the three steps determine all six weights.
    No nonzero or balance condition on the weights is needed. -/
theorem particle_exchange_unique (w : rw_marked Q e o f M D₀ P)
    (first : ExchangeAction Q e o U₁ D₁ U₂ D₂ U₃ D₃ e o o o A₁ E₁ F₁ G₁)
    (second : ExchangeAction Q e o U₁ D₁ U₂ D₂ U₃ D₃ e e o o A₂ E₂ F₂ G₂)
    (third : ExchangeAction Q e o U₁ D₁ U₂ D₂ U₃ D₃ e e e o A₃ E₃ F₃ G₃)
    (first' : ExchangeAction Q e o V₁ H₁ V₂ H₂ V₃ H₃ e o o o A₁ E₁ F₁ G₁)
    (second' : ExchangeAction Q e o V₁ H₁ V₂ H₂ V₃ H₃ e e o o A₂ E₂ F₂ G₂)
    (third' : ExchangeAction Q e o V₁ H₁ V₂ H₂ V₃ H₃ e e e o A₃ E₃ F₃ G₃) :
    SameRow Q U₁ V₁ ∧ SameRow Q D₁ H₁ ∧ SameRow Q U₂ V₂ ∧
    SameRow Q D₂ H₂ ∧ SameRow Q U₃ V₃ ∧ SameRow Q D₃ H₃ := by
  obtain ⟨a,b,c,d,g,h⟩ := particle_exchange_steps w first second third
  obtain ⟨i,j,k,l,m,n⟩ := particle_exchange_steps w first' second' third'
  exact ⟨am_trans a (am_rev i),an_unique w (an_swap w b) (an_swap w j),
    am_trans c (am_rev k),an_unique w (an_swap w d) (an_swap w l),
    am_trans g (am_rev m),an_unique w (an_swap w h) (an_swap w n)⟩

#print axioms ExchangeAction
#print axioms particle_exchange_middle
#print axioms particle_exchange
#print axioms particle_exchange_steps
#print axioms particle_exchange_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import ParticleTogetherMinus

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

/-- A live coupling and its pullback by one exact area action
    cannot share a nonunit trace gain. The cycle carries U R to
    R V. A sign change in both tables therefore equates the U and V
    readings. Since W U = V and U is onto, W then fixes every reading.
    Its square reverses both inputs, contradicting a live value. -/
theorem particle_together_exclude (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (neg : IntrinsicSum Q e g o)
    (split : SplitMotion Q K B' R') (ks : TableAction K S')
    (inv : ∀ u v, R' u v ↔ S' v u)
    (area : ∀ x y u v a, R' x u → R' y v → wa Q e f o x y a → wa Q e f o u v a)
    (ih : SectionMove R' I' H')
    (kh : TableAction K (AreaOutput Q e o f H'))
    (kj : TableAction K (AreaOutput Q e o f J'))
    (wu : ∀ x u p, AreaOutput Q e o f H' x u → AreaOutput Q e o f J' u p →
      AreaOutput Q e o f I' x p)
    (square : ∀ x u p, AreaOutput Q e o f J' x u → AreaOutput Q e o f J' u p →
      IntrinsicSum Q x p o)
    (c : Coupling Q e o t K Φ) (live : ∃ x y z, Φ x y z ∧ ¬ SameRow Q z o)
    (d : Coupling Q e o t K Ψ) (move : CouplingMove (AreaOutput Q e o f H') Ψ Φ)
    (left : CoupledTrace Q e o R' S' Φ q)
    (right : CoupledTrace Q e o R' S' Ψ q) : SameRow Q q e := by
  have law := an_group w
  obtain ⟨h,qh⟩ := law.reversible.onto q e
  rcases ro_cases w h with ho|nh
  · exact (rc_add_zero w ho).mp qh
  have ne : ¬ SameRow Q q e := fun eq =>
    nh (law.cancel qh (law.reversible.toProbeSum.zero (ra_origin w) q).2 (am_rev eq))
  have reverseLeft := particle_together_minus w kc lp two three select neg split ks inv c left ne
  have reverseRight := particle_together_minus w kc lp two three select neg split ks inv d right ne
  have fixed : ∀ x y u v a b, AreaOutput Q e o f J' x u → AreaOutput Q e o f J' y v →
      Φ x y a → Φ u v b → SameRow Q a b := by
    intro x y u v a b xu yv xa ub
    obtain ⟨s,sx⟩ := kh.onto x
    obtain ⟨t',ty⟩ := kh.onto y
    obtain ⟨i,si⟩ := split.1.total s
    obtain ⟨j,tj⟩ := split.1.total t'
    obtain ⟨p,up⟩ := split.1.total u
    obtain ⟨l,vl⟩ := split.1.total v
    have ip := particle_closure_move (I':=I') (H':=H') w kc lp split.1 ks inv area ih
      si up (wu s x u sx xu)
    have jl := particle_closure_move (I':=I') (H':=H') w kc lp split.1 ks inv area ih
      tj vl (wu t' y v ty yv)
    obtain ⟨m,pm⟩ := (particle_span w kc two three (c.2.1 p) l).1
    have am := reverseRight s t' i j a m si tj ((move s t' x y sx ty a).mpr xa)
      ((move i j p l ip jl m).mpr pm)
    have bm := reverseLeft u v p l b m up vl ub pm
    exact an_unique w (an_swap w am) (an_swap w bm)
  obtain ⟨x,y,a,xa,na⟩ := live
  obtain ⟨u,xu⟩ := kj.total x
  obtain ⟨v,yv⟩ := kj.total y
  obtain ⟨p,up⟩ := kj.total u
  obtain ⟨l,vl⟩ := kj.total v
  obtain ⟨b,ub⟩ := (particle_span w kc two three (c.2.1 u) v).1
  obtain ⟨z,pz⟩ := (particle_span w kc two three (c.2.1 p) l).1
  have az := am_trans (fixed x y u v a b xu yv xa ub) (fixed u v p l b z up vl ub pz)
  have opp := particle_together_odd w kc lp two three select neg c
    (square x u p xu up) (square y v l yv vl) xa pz
  exact False.elim (na ((an_fixed w opp).mp az))

#print axioms particle_together_exclude
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

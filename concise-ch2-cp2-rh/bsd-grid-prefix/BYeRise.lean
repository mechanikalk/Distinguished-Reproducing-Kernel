import BYeScan

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Observe just the first output of each original scan. The second
    output is existentially hidden, as it is in BUCount. -/
def BYeRise (Q : X → X → Prop) (e o : X) (H : X → Prop) (t : X) : Prop :=
  ∃ n a u b v, rc_count Q e o n ∧ IntrinsicSum Q n e t ∧
    CountRead Q e o H n a u ∧ CountRead Q e o H t b v ∧ ¬ SameRow Q a b

theorem bye_rise (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BYeRise Q e o (BBHit Q e o f K L A B p) t ↔ BBHit Q e o f K L A B p t := by
  constructor
  · rintro ⟨n,a,u,b,v,hn,next,left,right,ne⟩
    rcases bye_step w kc lc hn next left right with hit|skip
    · exact hit.1
    exact (ne skip.2.1).elim
  intro hit
  obtain ⟨n,hn,next⟩ := (rc_cases ht).resolve_left nt
  obtain ⟨a,u,left,_⟩ := bye_scan w kc lc hA hB hp hn
  obtain ⟨b,v,right,_⟩ := bye_scan w kc lc hA hB hp ht
  refine ⟨n,a,u,b,v,hn,next,left,right,?_⟩
  rcases bye_step w kc lc hn next left right with ⟨_,ab,_⟩|skip
  · intro same
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    have eo := (an_group w).cancel ab (zero a).2 (am_rev same)
    exact am_one_live w eo
  exact (skip.1 hit).elim

#print axioms BYeRise
#print axioms bye_rise
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

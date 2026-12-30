import BXzReturn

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

/-- Factor a common multiple, keeping just the blank prime columns
    outside t. The two implications will be used on different scans. -/
theorem bya_select (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (ht : rc_count Q e o t)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧ BSpAvoid Q e o t s ∧
      (∀ p, CountPrime Q e o p → CountDvd Q e o p s → ∀ y, F p y → SameRow Q y o) ∧
      ∀ p, CountPrime Q e o p → CountDvd Q e o p m → ¬ CountDvd Q e o p t →
        (∀ y, F p y → SameRow Q y o) → CountDvd Q e o p s := by
  have test := bxy_blank w data
  refine count_prime_induction w hm nm (fun m =>
    ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧ BSpAvoid Q e o t s ∧
      (∀ p, CountPrime Q e o p → CountDvd Q e o p s → ∀ y, F p y → SameRow Q y o) ∧
      ∀ p, CountPrime Q e o p → CountDvd Q e o p m → ¬ CountDvd Q e o p t →
        (∀ y, F p y → SameRow Q y o) → CountDvd Q e o p s) ?_ ?_
  · intro a ae
    have stop : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p e :=
      fun p hp pe => bsp_avoid_unit w e p hp pe pe
    exact ⟨e,count_one w,am_one_live w,fun p hp pe => (stop p hp pe).elim,
      fun p hp pe => (stop p hp pe).elim,fun _ _ pa _ _ => cd_move w pa am_refl ae⟩
  rintro p a b hp ha _ ⟨s,hs,ns,avoid,zeros,all⟩ pa
  have split : (¬ CountDvd Q e o p t ∧ ∀ y, F p y → SameRow Q y o) ∨
      ¬ (¬ CountDvd Q e o p t ∧ ∀ y, F p y → SameRow Q y o) := by
    rcases cd_decide w hp.1 ht with pt|pt
    · exact .inr (fun both => both.1 pt)
    rcases test.1 p hp.1 hp.2.1 with yes|no
    · exact .inl ⟨pt,yes⟩
    exact .inr (fun both => no both.2)
  rcases split with ⟨pt,zero⟩|no
  · obtain ⟨u,hu,ps⟩ := cd_mul w hp.1 hs
    refine ⟨u,hu,aq_live w ps hp.2.1 ns,(bsp_avoid_mul w hp hs ps pt).mpr avoid,?_,?_⟩
    · intro q hq qu
      rcases count_euclid w hq hp.1 hs ps qu with qp|qs
      · exact (test.2 q p hq.1 hq.2.1 (bhc_prime w hq hp qp)).mpr zero
      exact zeros q hq qs
    intro q hq qb qt blank
    rcases count_euclid w hq hp.1 ha pa qb with qp|qa
    · exact cd_trans w qp ⟨s,hs,ps⟩
    exact cd_trans w (all q hq qa qt blank) ⟨p,hp.1,aq_comm w ps (cd_axis w hs)⟩
  refine ⟨s,hs,ns,avoid,zeros,?_⟩
  intro q hq qb qt blank
  rcases count_euclid w hq hp.1 ha pa qb with qp|qa
  · have same := bhc_prime w hq hp qp
    exact (no ⟨fun pt => qt (cd_trans w qp pt),(test.2 q p hq.1 hq.2.1 same).mp blank⟩).elim
  exact all q hq qa qt blank

#print axioms bya_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

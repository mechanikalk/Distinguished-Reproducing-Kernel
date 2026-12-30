import BYxModel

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Zero length is exactly the absence of a marked pair. -/
theorem byy_zero (w : rw_marked Q e o f M D P)
    (marks : BCuList Q e o A B i F) :
    SameRow Q i o ↔ ∀ x y, ¬ F x y := by
  refine (marks (fun j H => rc_count Q e o j ∧
    (SameRow Q j o ↔ ∀ x y, ¬ H x y)) ?_ ?_).2
  · exact fun _ jo => ⟨rc_null jo,fun _ _ _ bad => bad,fun _ => jo⟩
  rintro j k H x y ⟨hj,_⟩ jk _ _
  exact ⟨rc_succ hj jk,fun ko => (roc_live w hj jk ko).elim,
    fun none => (none x y (.inr ⟨am_refl,am_refl⟩)).elim⟩

/-- Mark both sets in their original coordinates. Each fresh pair of
    the second list increases exactly one output length. A pair already
    present in the first list enters the intersection, and every other
    pair enlarges the union. -/
theorem byy_grid (w : rw_marked Q e o f M D P)
    (left : BCuList Q e o A B i F) (right : BCuList Q e o A B j H) :
    ∃ k q I J, BCuList Q e o A B k I ∧ BCuList Q e o A B q J ∧
      (∀ x y, I x y ↔ F x y ∨ H x y) ∧ (∀ x y, J x y ↔ F x y ∧ H x y) ∧
      ∃ u, IntrinsicSum Q i j u ∧ IntrinsicSum Q k q u := by
  have plus := (an_group w).reversible.toProbeSum.total
  refine right (fun j H =>
    ∃ k q I J, BCuList Q e o A B k I ∧ BCuList Q e o A B q J ∧
      (∀ x y, I x y ↔ F x y ∨ H x y) ∧ (∀ x y, J x y ↔ F x y ∧ H x y) ∧
      ∃ u, IntrinsicSum Q i j u ∧ IntrinsicSum Q k q u) ?_ ?_
  · intro j jo
    obtain ⟨u,ij⟩ := plus i j
    exact ⟨i,j,F,_,left,bcu_empty jo,
      fun _ _ => ⟨Or.inl,fun either => either.elim (fun v => v) (fun bad => bad.elim)⟩,
      fun _ _ => ⟨fun bad => bad.elim,fun both => both.2⟩,u,ij,ij⟩
  rintro j l H x y ⟨k,q,I,J,un,inter,join,meet,u,ij,kq⟩ jl pt fresh
  obtain ⟨v,uv⟩ := plus u e
  have il := az_rotate w ij jl uv
  rcases bsg_cases (x := x) (y := y) w left with old|new
  · have known : ∀ a b, SameRow Q a x → SameRow Q b y → F a b := by
      intro a b ax by'
      exact (bsg_cases (x := a) (y := b) w left).resolve_right
        (fun miss => miss x y old ax by')
    have add : BCuFresh Q J x y := fun a b hit =>
      fresh a b ((meet a b).mp hit).2
    obtain ⟨s,qs⟩ := plus q e
    refine ⟨k,s,I,_,un,bcu_insert inter qs pt add,?_,?_,v,il,az_rotate w kq qs uv⟩
    · intro a b
      constructor
      · intro hit
        exact ((join a b).mp hit).elim Or.inl (fun h => .inr (.inl h))
      rintro (fa|ha|⟨ax,by'⟩)
      · exact (join a b).mpr (.inl fa)
      · exact (join a b).mpr (.inr ha)
      exact (join a b).mpr (.inl (known a b ax by'))
    intro a b
    constructor
    · rintro (hit|⟨ax,by'⟩)
      · obtain ⟨fa,ha⟩ := (meet a b).mp hit
        exact ⟨fa,.inl ha⟩
      exact ⟨known a b ax by',.inr ⟨ax,by'⟩⟩
    rintro ⟨fa,ha|same⟩
    · exact .inl ((meet a b).mpr ⟨fa,ha⟩)
    exact .inr same
  have add : BCuFresh Q I x y := fun a b hit =>
    ((join a b).mp hit).elim (new a b) (fresh a b)
  obtain ⟨s,ks⟩ := plus k e
  refine ⟨s,q,_,J,bcu_insert un ks pt add,inter,?_,?_,v,il,bp_swap w kq uv ks⟩
  · intro a b
    constructor
    · rintro (hit|same)
      · exact ((join a b).mp hit).elim Or.inl (fun h => .inr (.inl h))
      exact .inr (.inr same)
    rintro (fa|ha|same)
    · exact .inl ((join a b).mpr (.inl fa))
    · exact .inl ((join a b).mpr (.inr ha))
    exact .inr same
  intro a b
  constructor
  · intro hit
    obtain ⟨fa,ha⟩ := (meet a b).mp hit
    exact ⟨fa,.inl ha⟩
  rintro ⟨fa,ha|⟨ax,by'⟩⟩
  · exact (meet a b).mpr ⟨fa,ha⟩
  exact (new a b fa (am_rev ax) (am_rev by')).elim

#print axioms byy_zero
#print axioms byy_grid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

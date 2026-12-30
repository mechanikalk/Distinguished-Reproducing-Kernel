import BZbBand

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

/-- Split one signed total at the same endpoint. If the inside term
    passes at 2m, a bound at 2m on either the full or the outside total
    gives a bound at m on the other. -/
def BZbSplit (Q : X → X → Prop) (e o t n : X) (G : X → X → Prop) : Prop :=
  (∃ x u v, BOTotal Q e o G n x ∧
    BOTotal Q e o (BFsKeep Q o (BFsInside Q e o t) G) n u ∧
    BOTotal Q e o (BFsKeep Q o (fun a => ¬ BFsInside Q e o t a) G) n v) ∧
  ∀ x u v, BOTotal Q e o G n x →
    BOTotal Q e o (BFsKeep Q o (BFsInside Q e o t) G) n u →
    BOTotal Q e o (BFsKeep Q o (fun a => ¬ BFsInside Q e o t a) G) n v →
    IntrinsicSum Q u v x ∧ ∀ m j, rc_count Q e o m → IntrinsicSum Q m m j →
      BEBox Q e o j e n u →
        (BEBox Q e o j e n x → BEBox Q e o m e n v) ∧
        (BEBox Q e o j e n v → BEBox Q e o m e n x)

theorem bzb_split (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (ht : rc_count Q e o t) (hn : rc_count Q e o n) : BZbSplit Q e o t n G := by
  have ok := bfs_inside w ht
  have left := bfs_keep w data ok
  have right := bfs_keep w data (bfs_neg ok)
  constructor
  · obtain ⟨x,full⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
    obtain ⟨u,part⟩ := bo_exists w (bo_sum_data w left) (rc_null am_refl) hn
    obtain ⟨v,rest⟩ := bo_exists w (bo_sum_data w right) (rc_null am_refl) hn
    exact ⟨x,u,v,full,part,rest⟩
  intro x u v full part rest
  have uv := (bfs_totals w left right data (bfs_add w data ok)).1 n u v x part rest full
  refine ⟨uv,?_⟩
  intro m j hm mm small
  exact byj_compare w hm mm hn (count_one w) (am_one_live w)
    (bo_signed w (bo_sum_data w data) full) (bo_signed w (bo_sum_data w right) rest)
    am_one_left uv small

#print axioms BZbSplit
#print axioms bzb_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

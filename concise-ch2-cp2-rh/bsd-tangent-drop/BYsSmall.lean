import BYsNear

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

/-- A family stable under row replacement and lines with an old input. -/
def BYsArm (Q : X → X → Prop) (e o A B : X) (C H : X → Prop) : Prop :=
  (∀ x, H x → BULive Q e o A B x) ∧
  (∀ x y, H x → SameRow Q x y → H y) ∧
  ∀ c x z, C c → H x → BULine Q e o A B c x z → H z

/-- No free span over C is contained in this family. -/
def BYsSmall (Q : X → X → Prop) (e o A B : X) (C H : X → Prop) : Prop :=
  ∀ y, BULive Q e o A B y → BUFree Q e o A B C y →
    (∀ z, BUSpan Q e o A B C y z → H z) → False

theorem bys_include (w : rw_marked Q e o f M D P)
    (arm : BYsArm Q e o A B C H') (hit : H' x) (near : BYsNear Q e o A B C x y) :
    H' y := by
  rcases near with xy|⟨c,cc,line⟩
  · exact arm.2.1 x y hit xy
  exact arm.2.2 c x y cc hit (byr_swap w (byr_rotate w line))

theorem bys_slice (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (closed : BUClosed Q e o A B C) (pt : BULive Q e o A B x) (nx : ¬ C x) :
    BYsArm Q e o A B C (BYsNear Q e o A B C x) := by
  refine ⟨?_,?_,fun _ _ _ old near line => bys_old w hA hB closed nx near old line⟩
  · intro y xy
    have all : BUClosed Q e o A B (BULive Q e o A B) := bu_live_closed w
    exact bys_include w ⟨all.1,all.2.1,fun c y z cc => all.2.2 c y z (closed.1 c cc)⟩ pt xy
  · intro y z xy yz
    exact bys_near_trans w hA hB closed nx xy (.inl yz)

theorem bys_union (left : BYsArm Q e o A B C H') (right : BYsArm Q e o A B C I') :
    BYsArm Q e o A B C (fun x => H' x ∨ I' x) :=
  ⟨fun x h => h.elim (left.1 x) (right.1 x),
    fun x y h xy => h.elim (fun l => .inl (left.2.1 x y l xy))
      (fun r => .inr (right.2.1 x y r xy)),
    fun c x z cc h line => h.elim (fun l => .inl (left.2.2 c x z cc l line))
      (fun r => .inr (right.2.2 c x z cc r line))⟩

/-- Adjoining one old translate preserves smallness. If a covered free span
    meets that translate it recovers its centre. Drop strictly there. The
    smaller span misses the entire translate and would already be covered. -/
theorem bys_small (w : rw_marked Q e o f M D P)
    (closed : BUClosed Q e o A B C) (small : BYsSmall Q e o A B C H') (nx : ¬ C x) :
    BYsSmall Q e o A B C (fun z => H' z ∨ BYsNear Q e o A B C x z) := by
  intro y live free cover
  have span := bu_span w closed live
  have miss : ¬ BUSpan Q e o A B C y x := by
    intro yx
    obtain ⟨t,xt,nt,no⟩ := free.2 x yx nx
    have yt := bu_nested yx xt
    have pt := span.1 t yt
    apply small t pt (bu_replace free yt nt)
    intro z tz
    rcases cover z (bu_nested yt tz) with hit|near
    · exact hit
    have sub := bu_span w closed pt
    exact (no (bys_include w ⟨sub.1,sub.2.1,fun _ _ _ cc => sub.2.2 _ _ _ (bu_old cc)⟩
      tz (bys_near_rev w near))).elim
  apply small y live free
  intro z yz
  rcases cover z yz with hit|near
  · exact hit
  exact (miss (bys_include w ⟨span.1,span.2.1,fun _ _ _ cc => span.2.2 _ _ _ (bu_old cc)⟩
    yz (bys_near_rev w near))).elim

#print axioms BYsArm
#print axioms BYsSmall
#print axioms bys_include
#print axioms bys_slice
#print axioms bys_union
#print axioms bys_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

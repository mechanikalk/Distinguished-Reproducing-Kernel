import BRvReturn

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

/-- The two row comparisons decide membership in a finite list of
    signed points, even when membership in the whole span is unknown. -/
theorem bsg_cases (w : rw_marked Q e o f M D P) (marks : BCuList Q e o A B i H) :
    H x y ∨ BCuFresh Q H x y := by
  refine marks (fun _ F => F x y ∨ BCuFresh Q F x y)
    (fun _ _ => .inr (fun _ _ bad _ _ => bad)) ?_
  intro _ _ _ u v prev _ _ _
  rcases prev with hit|fresh
  · exact .inl (.inl hit)
  have pair : (SameRow Q x u ∧ SameRow Q y v) ∨ ¬ (SameRow Q x u ∧ SameRow Q y v) := by
    rcases hs_row_cases w x u with xu|nx
    · rcases hs_row_cases w y v with yv|ny
      · exact .inl ⟨xu,yv⟩
      exact .inr (fun same => ny same.2)
    exact .inr (fun same => nx same.1)
  rcases pair with same|no
  · exact .inl (.inr same)
  refine .inr ?_
  rintro a b (hit|⟨au,bv⟩) xa yb
  · exact fresh a b hit xa yb
  exact no ⟨am_trans xa au,am_trans yb bv⟩

/-- A positive list in a closed span can include any prescribed
    signed point of that span while keeping the same size. -/
theorem bsg_include (w : rw_marked Q e o f M D P) (old : BUClosed Q e o A B C)
    (marks : BCuList Q e o A B i H) (inside : ∀ a b, H a b → C a)
    (ni : ¬ SameRow Q i o) (pt : BUPoint Q e o A B x y) (cx : C x) :
    ∃ J, BCuList Q e o A B i J ∧ (∀ a b, J a b → C a) ∧ J x y := by
  refine (marks (fun k F => BCuList Q e o A B k F ∧
    ((∀ a b, F a b → C a) → ¬ SameRow Q k o →
      ∃ J, BCuList Q e o A B k J ∧ (∀ a b, J a b → C a) ∧ J x y)) ?_ ?_).2 inside ni
  · exact fun _ ko => ⟨bcu_empty ko,fun _ nk => (nk ko).elim⟩
  rintro _ _ _ _ _ ⟨prev,_⟩ step last fresh
  have next := bcu_insert prev step last fresh
  refine ⟨next,?_⟩
  intro sub _
  rcases bsg_cases (x := x) (y := y) w prev with hit|new
  · exact ⟨_,next,sub,.inl hit⟩
  refine ⟨_,bcu_insert prev step pt new,?_,.inr ⟨am_refl,am_refl⟩⟩
  rintro a b (hit|⟨ax,_⟩)
  · exact sub a b (.inl hit)
  exact old.2.1 x a cx (am_rev ax)

/-- Marking an already selected pair again leaves the entire scan
    unchanged at every prime. -/
theorem bsg_same_tally (w : rw_marked Q e o f M D P)
    (marks : BCuList Q e o A B i H) (hit : H x y) :
    BVTally Q e o A B p (BVInsert Q H x y) N ↔ BVTally Q e o A B p H N := by
  have test : ∀ t, BVLeft Q e o A B p (BVInsert Q H x y) t ↔ BVLeft Q e o A B p H t := by
    intro t
    constructor
    · rintro ⟨yes,no⟩
      refine ⟨yes,?_⟩
      rintro ⟨a,b,prior,cell⟩
      exact no ⟨a,b,.inl prior,cell⟩
    rintro ⟨yes,no⟩
    refine ⟨yes,?_⟩
    rintro ⟨a,b,prior|⟨ax,by'⟩,cell⟩
    · exact no ⟨a,b,prior,cell⟩
    have ab := (bsg_cases (x := a) (y := b) w marks).resolve_right
      (fun fresh => fresh x y hit ax by')
    exact no ⟨a,b,ab,cell⟩
  constructor
  · rintro ⟨m,a,s,pp,read,ae⟩
    exact ⟨m,a,s,pp,bv_scan read test,ae⟩
  rintro ⟨m,a,s,pp,read,ae⟩
  exact ⟨m,a,s,pp,bv_scan read (fun t => (test t).symm),ae⟩

theorem bsg_marks (w : rw_marked Q e o f M D P) (pick : BVPick Q e o A B i C H) :
    BCuList Q e o A B i H := by
  have marks := (bv_forget w pick).2.1
  refine marks (BCuList Q e o A B) (fun _ io => bcu_empty io) ?_
  exact fun _ _ _ _ _ prev step pt fresh =>
    bcu_insert prev step pt (fun a b hit xa _ => fresh a b hit xa)

#print axioms bsg_cases
#print axioms bsg_include
#print axioms bsg_same_tally
#print axioms bsg_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

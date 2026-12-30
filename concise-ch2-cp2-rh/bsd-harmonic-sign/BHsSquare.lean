import BCeReturn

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

/-- Every whole root has the same square as its count magnitude.
    That magnitude is at most the square, so an upper count bound
    for a suffices for the entire search. -/
theorem bhs_square (w : rw_marked Q e o f M D P) (ha : Whole Q e o a) :
    (∃ x, Whole Q e o x ∧ am_mul Q e o x x a) ∨
    ¬ (∃ x, Whole Q e o x ∧ am_mul Q e o x x a) := by
  obtain ⟨r,hr,ar⟩ : ∃ r, rc_count Q e o r ∧ Within Q e o a r := by
    rcases ha with h | ⟨n,hn,na⟩
    · exact ⟨a,h,bo_inside w⟩
    exact ⟨o,rc_null am_refl,n,hn,an_swap w na⟩
  have test : ∀ x, rc_count Q e o x → Within Q e o x r →
      am_mul Q e o x x a ∨ ¬ am_mul Q e o x x a := by
    intro x hx _
    obtain ⟨u,xx,unique⟩ := am_total w (cd_axis w hx) x
    rcases hs_row_cases w a u with au | ne
    · exact .inl (am_move w xx am_refl am_refl (am_rev au))
    exact .inr (fun hit => ne (unique a hit))
  rcases bce_search (C := fun x => am_mul Q e o x x a) w hr test
      (fun _ _ xy xx => am_move w xx xy xy am_refl) with ⟨x,hx,_,xx⟩ | miss
  · exact .inl ⟨x,.inl hx,xx⟩
  refine .inr ?_
  rintro ⟨x,hx,xx⟩
  rcases hx with h | ⟨n,hn,nx⟩
  · exact miss ⟨x,h,within_trans w (count_square_bound w h xx) ar,xx⟩
  have nn := bs_neg_sq w xx (an_swap w nx)
  exact miss ⟨n,hn,within_trans w (count_square_bound w hn nn) ar,nn⟩

#print axioms bhs_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

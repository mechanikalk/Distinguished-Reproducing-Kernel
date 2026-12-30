import BYsSplit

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

/-- Every new position has a proper repeated-input output. Every such
    output gives the same cut, regardless of the ordinate chosen. -/
theorem bys_all (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C) (live : BULive Q e o A B r)
    (free : BUFree Q e o A B C r) (got : BUSpan Q e o A B C r x) (nx : ¬ C x) :
    (∃ t, BULine Q e o A B x x t ∧ ¬ SameRow Q x t) ∧
    ∀ t, BULine Q e o A B x x t → ¬ SameRow Q x t → BYsCut Q e o A B C x t := by
  have fresh := bu_replace free got nx
  obtain ⟨v,pt⟩ := (bu_span w closed live).1 x got
  obtain ⟨i,_,_,_,_,_,tan,form,pair,law⟩ := byr_tangent w hA hB pt
    (byr_live w hA hB mask nh closed fresh pt)
  have cut := bys_split w hA hB mask nh closed fresh tan form pair law
  have line := (bcu_lines w tan).1
  have ne : ¬ SameRow Q x i :=
    fun eq => cut.2.2.1 ((bu_span w closed ⟨_,tan.2.2.1⟩).2.1 i x bu_seed (am_rev eq))
  refine ⟨⟨i,line,ne⟩,?_⟩
  intro t hit nt
  have it := byr_unique w hA hB mask nh pt line hit ne nt
  have backup := tan
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rr,si,mm⟩ := backup
  have shifted := bcu_move w tan.2.2.1 it am_refl
  have shift := bcu_at_move w tan.2.2.2.2.2.2.2.1 am_refl am_refl it am_refl
  exact bys_split w hA hB mask nh closed fresh
    ⟨pt,pt,shifted,tan.2.2.2.1,tan.2.2.2.2.1,tan.2.2.2.2.2.1,
      tan.2.2.2.2.2.2.1,shift,_,_,rr,(ag_rows w am_refl it am_refl).mp si,mm⟩ form pair law

/-- The strict witness in BUFree can always be required to be the
    repeated-input output itself. This test uses only the original
    row, line and closure predicates. -/
def BYsCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
  ∀ C r, BUClosed Q e o A B C → BULive Q e o A B r →
    (BUFree Q e o A B C r ↔
      ¬ C r ∧ ∀ x, BUSpan Q e o A B C r x → ¬ C x →
        ∃ t, BULine Q e o A B x x t ∧ ¬ C t ∧ ¬ BUSpan Q e o A B C t x) ∧
    (BUFree Q e o A B C r → ∀ x, BUSpan Q e o A B C r x → ¬ C x →
      (∃ t, BULine Q e o A B x x t ∧ ¬ SameRow Q x t) ∧
      ∀ t, BULine Q e o A B x x t → ¬ SameRow Q x t → BYsCut Q e o A B C x t)

theorem bys_core (w : rw_marked Q e o f M D P) : BYsCore Q e o := by
  intro A B h hA hB mask nh C r closed live
  refine ⟨⟨?_,?_⟩,fun free _ => bys_all w hA hB mask nh closed live free⟩
  · intro free
    refine ⟨free.1,?_⟩
    intro x got nx
    obtain ⟨⟨t,line,ne⟩,all⟩ := bys_all w hA hB mask nh closed live free got nx
    have cut := all t line ne
    exact ⟨t,line,cut.2.1,cut.2.2.1⟩
  rintro ⟨nr,all⟩
  refine ⟨nr,?_⟩
  intro x got nx
  obtain ⟨t,line,nt,miss⟩ := all x got nx
  have span := bu_span w closed ((bu_span w closed live).1 x got)
  exact ⟨t,span.2.2 x x t bu_seed bu_seed line,nt,miss⟩

theorem bys_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L f, Origin Q o ∧ rax_solution Q e K L ∧
      (BYsCore Q e o) ∧
      hs_member K L (BYsCore Q e o) ∧
      ∃ M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bys_core w
  exact ⟨o,_,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,w,kc,lc⟩

#print axioms bys_all
#print axioms BYsCore
#print axioms bys_core
#print axioms bys_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

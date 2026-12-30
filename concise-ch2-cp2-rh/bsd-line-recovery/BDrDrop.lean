import BDrRoot
import BUChain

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

theorem bdr_distinct (w : rw_marked Q e o f M D P)
    (closed : BUClosed Q e o A B C) (pt : BULive Q e o A B u)
    (no : ¬ BUSpan Q e o A B C u x) : ¬ SameRow Q x u :=
  fun xu => no ((bu_span w closed pt).2.1 u x bu_seed (am_rev xu))

/-- Make strict descents over the very same preceding family.
    At least one of the first four has nonzero ordinate. -/
theorem bdr_drop (w : rw_marked Q e o f M D P)
    (closed : BUClosed Q e o A B C) (pt : BULive Q e o A B x)
    (free : BUFree Q e o A B C x) :
    ∃ u v, BUPoint Q e o A B u v ∧ ¬ SameRow Q v o ∧
      BUSpan Q e o A B C x u ∧ ¬ C u ∧ ¬ BUSpan Q e o A B C u x := by
  have span := bu_span w closed pt
  obtain ⟨a,xa,na,ax⟩ := free.2 x bu_seed free.1
  obtain ⟨i,ai⟩ := span.1 a xa
  rcases hs_row_cases w i o with io|ni
  · obtain ⟨b,ab,nb,ba⟩ := free.2 a xa na
    have xb := bu_nested xa ab
    have bx : ¬ BUSpan Q e o A B C b x := fun back => ax (bu_nested ab back)
    obtain ⟨j,bj⟩ := span.1 b xb
    rcases hs_row_cases w j o with jo|nj
    · obtain ⟨c,bc,nc,cb⟩ := free.2 b xb nb
      have xc := bu_nested xb bc
      have cx : ¬ BUSpan Q e o A B C c x := fun back => bx (bu_nested bc back)
      obtain ⟨k,ck⟩ := span.1 c xc
      rcases hs_row_cases w k o with ko|nk
      · obtain ⟨d,cd,nd,dc⟩ := free.2 c xc nc
        have xd := bu_nested xc cd
        obtain ⟨l,dl⟩ := span.1 d xd
        refine ⟨d,l,dl,?_,xd,nd,fun back => cx (bu_nested cd back)⟩
        intro lo
        have nab := bdr_distinct w closed ⟨j,bj⟩ ba
        have nbc := bdr_distinct w closed ⟨k,ck⟩ cb
        have ncd := bdr_distinct w closed ⟨l,dl⟩ dc
        have ca : ¬ BUSpan Q e o A B C c a := fun back => ba (bu_nested bc back)
        have nac := bdr_distinct w closed ⟨k,ck⟩ ca
        have nbd := bdr_distinct w closed ⟨l,dl⟩ (fun back => cb (bu_nested cd back))
        have nad := bdr_distinct w closed ⟨l,dl⟩ (fun back => ca (bu_nested cd back))
        obtain ⟨s,add⟩ := (an_group w).reversible.toProbeSum.total a b
        exact ncd ((an_group w).cancel (bdr_third w ai bj ck io jo ko nab nac nbc add)
          (bdr_third w ai bj dl io jo lo nab nad nbd add) am_refl)
      exact ⟨c,k,ck,nk,xc,nc,cx⟩
    exact ⟨b,j,bj,nj,xb,nb,bx⟩
  exact ⟨a,i,ai,ni,xa,na,ax⟩

#print axioms bdr_distinct
#print axioms bdr_drop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

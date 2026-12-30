import BYdRank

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

/-- Fix the seeds before receiving any depth, row or finite support.
    The seeds are precisely the marked abscissae. Their recovered
    family is the original C, also for every prospective extension. -/
theorem byd_seeds (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (pick : BVPick Q e o A B i C F) :
    ∃ T : X → Prop, (∀ x, T x ↔ ∃ y, F x y) ∧
      ∀ j H s, BORepeat Q e o (BUCoeff Q e o A B h) j H →
        rc_count Q e o s → ¬ SameRow Q s o →
          BZkChain Q e o (BYdSpan Q e o A B j H s) i T ∧
          (∀ z, BYdSpan Q e o A B j H s T z ↔ C z) ∧
          ∀ x, BZkStep Q (BYdSpan Q e o A B j H s) T x ↔
            BULive Q e o A B x ∧ BUFree Q e o A B C x := by
  have saved : BUChain Q e o A B i C ∧
      ∃ T : X → Prop, (∀ x, T x ↔ ∃ y, F x y) ∧
        ∀ j H s, BORepeat Q e o (BUCoeff Q e o A B h) j H →
          rc_count Q e o s → ¬ SameRow Q s o →
            BZkChain Q e o (BYdSpan Q e o A B j H s) i T ∧
            ∀ z, BYdSpan Q e o A B j H s T z ↔ C z := by
    refine pick (fun l U I => BUChain Q e o A B l U ∧
      ∃ T : X → Prop, (∀ x, T x ↔ ∃ y, I x y) ∧
        ∀ j H s, BORepeat Q e o (BUCoeff Q e o A B h) j H →
          rc_count Q e o s → ¬ SameRow Q s o →
            BZkChain Q e o (BYdSpan Q e o A B j H s) l T ∧
            ∀ z, BYdSpan Q e o A B j H s T z ↔ U z) ?_ ?_
    · intro l lo
      refine ⟨bu_begin lo,fun _ => False,fun _ =>
        ⟨fun h => h.elim,fun h => h.elim (fun _ bad => bad)⟩,?_⟩
      intro j H s path hs ns
      exact ⟨fun _ start _ => start l lo,bzk_empty (O:=BYdSpan Q e o A B j H s) w
        (fun T z => byd_span (C:=T) (t:=z) w hA hB mask nh path hs ns)⟩
    rintro l m U I x y ⟨prior,T,seeds,all⟩ lm pt free
    have live : BULive Q e o A B x := ⟨y,pt⟩
    refine ⟨bu_more prior lm live free,fun a => T a ∨ SameRow Q x a,?_,?_⟩
    · intro a
      constructor
      · rintro (old|xa)
        · obtain ⟨b,ab⟩ := (seeds a).mp old
          exact ⟨b,.inl ab⟩
        exact ⟨y,.inr ⟨am_rev xa,am_refl⟩⟩
      rintro ⟨b,old|⟨ax,_⟩⟩
      · exact .inl ((seeds a).mpr ⟨b,old⟩)
      exact .inr (am_rev ax)
    intro j H s path hs ns
    obtain ⟨steps,same⟩ := all j H s path hs ns
    have obs := fun V z => byd_span (C:=V) (t:=z) w hA hB mask nh path hs ns
    have closed := (bu_closed w prior).2
    have take := (bzk_step w hA hB obs closed same).mpr ⟨live,free⟩
    exact ⟨fun R start step => step l m T x (steps R start step) lm take,
      fun _ => bzk_span w hA hB obs closed same live⟩
  obtain ⟨chain,T,seeds,all⟩ := saved
  refine ⟨T,seeds,?_⟩
  intro j H s path hs ns
  obtain ⟨steps,same⟩ := all j H s path hs ns
  have obs := fun V z => byd_span (C:=V) (t:=z) w hA hB mask nh path hs ns
  exact ⟨steps,same,fun _ => bzk_step w hA hB obs (bu_closed w chain).2 same⟩

#print axioms byd_seeds
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

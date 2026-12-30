import BZkStep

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

/-- Store only successive seed positions. In the result the observation
    is fixed to the original total or to its square test. -/
def BZkChain (Q : X → X → Prop) (e o : X) (O : (X → Prop) → X → Prop)
    (i : X) (C : X → Prop) : Prop :=
  ∀ R : X → (X → Prop) → Prop,
    (∀ s, SameRow Q s o → R s (fun _ => False)) →
    (∀ s t H x, R s H → IntrinsicSum Q s e t → BZkStep Q O H x →
      R t (fun a => H a ∨ SameRow Q x a)) → R i C

theorem bzk_empty (w : rw_marked Q e o f M D P)
    {O : (X → Prop) → X → Prop} (obs : ∀ T z, O T z ↔ BZkBox Q e o A B T z) :
    ∀ t, O (fun _ => False) t ↔ False := by
  intro t
  refine ⟨?_,fun h => h.elim⟩
  intro hit
  obtain ⟨_,_,_,_,read⟩ := (obs _ t).mp hit
  exact bzk_sound w (fun _ _ _ h => h) read
    (bu_closed w (bu_begin (s:=o) (A:=A) (B:=B) am_refl)).2 (fun _ h _ => h)

theorem bzk_lift (w : rw_marked Q e o f M D P)
    {O : (X → Prop) → X → Prop}
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (obs : ∀ T z, O T z ↔ BZkBox Q e o A B T z)
    (chain : BUChain Q e o A B i C) :
    ∃ T, BZkChain Q e o O i T ∧ ∀ z, O T z ↔ C z := by
  refine (chain (fun k H => BUChain Q e o A B k H ∧
    ∃ T, BZkChain Q e o O k T ∧ ∀ z, O T z ↔ H z) ?_ ?_).2
  · exact fun _ so => ⟨bu_begin so,_,fun _ start _ => start _ so,bzk_empty w obs⟩
  rintro s t H x ⟨prior,T,steps,same⟩ st pt free
  have closed := (bu_closed w prior).2
  have take := (bzk_step w hA hB obs closed same).mpr ⟨pt,free⟩
  exact ⟨bu_more prior st pt free,_,fun R start step =>
    step s t T x (steps R start step) st take,fun _ => bzk_span w hA hB obs closed same pt⟩

theorem bzk_restore (w : rw_marked Q e o f M D P)
    {O : (X → Prop) → X → Prop}
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (obs : ∀ T z, O T z ↔ BZkBox Q e o A B T z)
    (steps : BZkChain Q e o O i C) :
    ∃ H, BUChain Q e o A B i H ∧ ∀ z, O C z ↔ H z := by
  refine steps (fun k T => ∃ H, BUChain Q e o A B k H ∧ ∀ z, O T z ↔ H z) ?_ ?_
  · exact fun _ so => ⟨_,bu_begin so,bzk_empty w obs⟩
  rintro s t T x ⟨H,prior,same⟩ st take
  have closed := (bu_closed w prior).2
  obtain ⟨pt,free⟩ := (bzk_step w hA hB obs closed same).mp take
  exact ⟨_,bu_more prior st pt free,fun _ => bzk_span w hA hB obs closed same pt⟩

#print axioms BZkChain
#print axioms bzk_empty
#print axioms bzk_lift
#print axioms bzk_restore
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

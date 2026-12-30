import BInCross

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Relative to P_(2k), one point of P_k outside it already
    recovers every position of P_k. Thus none is free over P_(2k). -/
theorem bin_layer_span (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hk : Whole Q e o k) (ek : BPEven Q e o n k) (nk : am_mul Q e o n k l)
    (px : BPoFamily Q e o A B n k x) (miss : ¬ BPoFamily Q e o A B n l x) :
    ∀ y, BUSpan Q e o A B (BPoFamily Q e o A B n l) x y ↔ BPoFamily Q e o A B n k y := by
  have old := bpo_closed w two prime hA hB hk ek
  have hl := whole_mul w (.inl prime.1) hk nk
  intro y
  constructor
  · exact fun xy => xy _ old (fun _ hit => ⟨hit.1,bin_layer_sub w prime hk nk hit.2⟩) px
  intro py
  rcases bin_layer_cases w prime hl py.1 with yes|no
  · exact bu_old yes
  rcases hs_row_cases w x y with xy|ne
  · exact fun H closed _ hx => closed.2.1 x y hx xy
  obtain ⟨a,pt⟩ := px.1
  obtain ⟨b,other⟩ := py.1
  obtain ⟨z,_,_,_,chord⟩ := bcu_secant w hA hB pt other ne
  have line := (bcu_lines w chord).1
  have pz := (bin_cross w two prime hA hB hk ek nk px py ne line).mpr
    ⟨fun h => (miss h).elim,fun h => (no h).elim⟩
  exact (bpo_back w line pz).1

def BInLayer (Q : X → X → Prop) (e o A B n k l : X) : Prop :=
  (∀ x y z, BPoFamily Q e o A B n k x → BPoFamily Q e o A B n k y → ¬ SameRow Q x y →
    BULine Q e o A B x y z → (BPoFamily Q e o A B n l z ↔
      (BPoFamily Q e o A B n l x ↔ BPoFamily Q e o A B n l y))) ∧
  ∀ x, BPoFamily Q e o A B n k x →
    ¬ BUFree Q e o A B (BPoFamily Q e o A B n l) x ∧
    (¬ BPoFamily Q e o A B n l x → ∀ y,
      BUSpan Q e o A B (BPoFamily Q e o A B n l) x y ↔ BPoFamily Q e o A B n k y)

theorem bin_layer_rule (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hk : Whole Q e o k) (ek : BPEven Q e o n k) (nk : am_mul Q e o n k l) :
    BInLayer Q e o A B n k l := by
  refine ⟨fun _ _ _ => bin_cross w two prime hA hB hk ek nk,?_⟩
  intro x px
  have span := bin_layer_span w two prime hA hB hk ek nk px
  refine ⟨?_,span⟩
  intro free
  obtain ⟨z,xz,miss,no⟩ := free.2 x bu_seed free.1
  have pz := (span free.1 z).mp xz
  exact no ((bin_layer_span w two prime hA hB hk ek nk pz miss x).mpr px)

#print axioms bin_layer_span
#print axioms BInLayer
#print axioms bin_layer_rule
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

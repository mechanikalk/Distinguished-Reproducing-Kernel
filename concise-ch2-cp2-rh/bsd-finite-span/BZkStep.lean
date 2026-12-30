import BZkBox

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

/-- Test the very same three occurrences of recovery as in BUFree.
    C contains just the seeds, not their closure. The first positive
    test also requires that the prospective seed be live. -/
def BZkStep (Q : X → X → Prop) (U : (X → Prop) → X → Prop)
    (C : X → Prop) (x : X) : Prop :=
  U (fun a => C a ∨ SameRow Q x a) x ∧ ¬ U C x ∧
    ∀ y, U (fun a => C a ∨ SameRow Q x a) y → ¬ U C y →
      ∃ z, U (fun a => C a ∨ SameRow Q y a) z ∧ ¬ U C z ∧
        ¬ U (fun a => C a ∨ SameRow Q z a) y

/-- An additional live seed recovers exactly the original relative span. -/
theorem bzk_span (w : rw_marked Q e o f M D P)
    {O : (X → Prop) → X → Prop}
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (obs : ∀ T z, O T z ↔ BZkBox Q e o A B T z)
    (old : BUClosed Q e o A B H') (same : ∀ t, O C t ↔ H' t)
    (live : BULive Q e o A B x) :
    O (fun a => C a ∨ SameRow Q x a) y ↔ BUSpan Q e o A B H' x y := by
  let S := fun a => C a ∨ SameRow Q x a
  constructor
  · intro seen
    obtain ⟨_,_,_,_,read⟩ := (obs S y).mp seen
    refine bzk_sound w (fun _ _ _ hit => hit) read (bu_span w old live) ?_
    rintro t (ct|xt) pt
    · exact bu_old ((same t).mp ((obs C t).mpr (bzk_start w hA hB ct pt)))
    exact (bu_span w old live).2.1 x t bu_seed xt
  intro hit
  refine (obs S y).mpr (hit (BZkBox Q e o A B S) (bzk_closed w) ?_
    (bzk_start w hA hB (.inr am_refl) live))
  intro t ht
  obtain ⟨_,_,_,_,read⟩ := (obs C t).mp ((same t).mpr ht)
  exact bzk_sound w (fun _ _ _ h => h) read (bzk_closed w)
    (fun _ seed pt => bzk_start w hA hB (.inl seed) pt)

/-- All failures, including failure of the reverse recovery, are tested
    over the identical earlier seeds. -/
theorem bzk_step (w : rw_marked Q e o f M D P)
    {O : (X → Prop) → X → Prop}
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (obs : ∀ T z, O T z ↔ BZkBox Q e o A B T z)
    (old : BUClosed Q e o A B H') (same : ∀ t, O C t ↔ H' t) :
    BZkStep Q O C x ↔ BULive Q e o A B x ∧ BUFree Q e o A B H' x := by
  have span := fun {a b} => bzk_span (x:=a) (y:=b) w hA hB obs old same
  constructor
  · rintro ⟨start,miss,down⟩
    have live := (bzk_closed w).1 x ((obs _ x).mp start)
    refine ⟨live,fun hx => miss ((same x).mpr hx),?_⟩
    intro y xy fresh
    have ly := (bu_span w old live).1 y xy
    obtain ⟨z,yz,new,back⟩ := down y ((span live).mpr xy) (fun hit => fresh ((same y).mp hit))
    have next := (span ly).mp yz
    have lz := (bu_span w old ly).1 z next
    exact ⟨z,next,fun hz => new ((same z).mpr hz),fun zy => back ((span lz).mpr zy)⟩
  rintro ⟨live,miss,down⟩
  refine ⟨(span live).mpr bu_seed,fun hit => miss ((same x).mp hit),?_⟩
  intro y seen fresh
  have xy := (span live).mp seen
  have ly := (bu_span w old live).1 y xy
  obtain ⟨z,yz,new,back⟩ := down y xy (fun hit => fresh ((same y).mpr hit))
  have lz := (bu_span w old ly).1 z yz
  exact ⟨z,(span ly).mpr yz,fun hz => new ((same z).mp hz),fun zy => back ((span lz).mp zy)⟩

#print axioms BZkStep
#print axioms bzk_span
#print axioms bzk_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

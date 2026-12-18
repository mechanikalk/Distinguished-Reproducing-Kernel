import RHRivalRank

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


open Concise.ClaudeModel Concise.ClaudeModel.Fld

variable {F : Type} [Fld F] {W : X → X → F} {ρ : F}

/-- If one minor is live and row x has a nonzero entry, then
    some live minor uses x as its first row. -/
theorem rival_through (live : testMinor W u v k l ≠ 𝟘) (nx : W x p ≠ 𝟘) :
    ∃ b c d, testMinor W x b c d ≠ 𝟘 := by
  rcases Fld.dec (testMinor W x u p k) 𝟘 with a|a
  · rcases Fld.dec (testMinor W x u p l) 𝟘 with b|b
    · rcases Fld.dec (testMinor W x v k l) 𝟘 with c|c
      · have id : testMinor W u v k l * W x p =
            (testMinor W x u p k * W v l + -(testMinor W x u p l * W v k)) +
            W u p * testMinor W x v k l := by
          unfold testMinor
          fring
        rw [a,b,c] at id
        exact (ClaudeModel.mul_ne live nx (id.trans (by fring))).elim
      exact ⟨v,k,l,c⟩
    exact ⟨u,p,l,b⟩
  exact ⟨u,p,k,a⟩

/-- A cubic answer always occurs on a live test. Even agreement
    of tests, coordinates, and a diagonal unit are unnecessary here. -/
theorem rival_witness (live : testMinor W u v k l ≠ 𝟘) (x y : X) :
    ∃ a b c d, testMinor W a b c d ≠ 𝟘 ∧
      testMinor (testColumn W x y) a b c d = (((𝟙 + W x y) * (𝟙 + W x y)) * (𝟙 + W x y)) * testMinor W a b c d := by
  have active {p : X} (nx : W x p ≠ 𝟘) :
      ∃ a b c d, testMinor W a b c d ≠ 𝟘 ∧
      testMinor (testColumn W x y) a b c d = (((𝟙 + W x y) * (𝟙 + W x y)) * (𝟙 + W x y)) * testMinor W a b c d := by
    obtain ⟨b,c,d,h⟩ := rival_through live nx
    refine ⟨x,b,c,d,h,?_⟩
    rw [rival_expand]
    have zero : testMinor W x x c d = 𝟘 := by unfold testMinor; fring
    rw [zero]
    fring
  rcases Fld.dec (W x y) 𝟘 with ey|ey
  · rcases Fld.dec (W x k) 𝟘 with ek|ek
    · rcases Fld.dec (W x l) 𝟘 with el|el
      · refine ⟨u,v,k,l,live,?_⟩
        unfold testMinor testColumn
        rw [ey,ek,el]
        fring
      exact active el
    exact active ek
  exact active ey

/-- Agreement just on live tests suffices for uniqueness of
    the multiplier. This argument never divides by the shift. -/
theorem rival_law (live : testMinor W u v k l ≠ 𝟘)
    (obs : ∀ a b c d, testMinor W a b c d ≠ 𝟘 →
      testMinor (testColumn W x y) a b c d = ρ * testMinor W a b c d) :
    ρ = (((𝟙 + W x y) * (𝟙 + W x y)) * (𝟙 + W x y)) := by
  obtain ⟨a,b,c,d,n,h⟩ := rival_witness live x y
  apply ClaudeModel.mul_cancel n
  rw [mulC _ ρ,← obs a b c d n,h,mulC]

/-- Agreement also on initially zero tests at a single contact
    is equivalent to rank two and forces agreement everywhere. -/
theorem rival_selection (hit : W e o = 𝟙) (live : testMinor W u v k l ≠ 𝟘) :
    ((∃ ρ, ∀ u v k l, testMinor (testColumn W e o) u v k l = ρ * testMinor W u v k l) ↔
      (∃ A B C D : X → F, ∀ u k, W u k = A u * B k + C u * D k)) ∧
    ((∃ A B C D : X → F, ∀ u k, W u k = A u * B k + C u * D k) ↔
      (∀ x y u v k l, testMinor (testColumn W x y) u v k l =
      (((𝟙 + W x y) * (𝟙 + W x y)) * (𝟙 + W x y)) * testMinor W u v k l)) := by
  have localize (all : ∀ x y u v k l, testMinor (testColumn W x y) u v k l =
      (((𝟙 + W x y) * (𝟙 + W x y)) * (𝟙 + W x y)) * testMinor W u v k l) :
      ∃ ρ, ∀ u v k l, testMinor (testColumn W e o) u v k l = ρ * testMinor W u v k l := ⟨_,all e o⟩
  have factor : (∃ ρ, ∀ u v k l, testMinor (testColumn W e o) u v k l = ρ * testMinor W u v k l) →
      ∃ A B C D : X → F, ∀ u k, W u k = A u * B k + C u * D k := fun ⟨_,obs⟩ => (rival_rank hit live obs).2
  exact ⟨⟨factor,fun h => localize (rival_cubic h)⟩,⟨rival_cubic,fun h => factor (localize h)⟩⟩

#print axioms rival_through
#print axioms rival_witness
#print axioms rival_law
#print axioms rival_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import RHRivalPivot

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

/-- The table need not come with coordinates, a symmetry or a
    dimension. The four factors are read from two rows and columns. -/
theorem rival_rank (hit : W e o = 𝟙) (live : testMinor W u v k l ≠ 𝟘)
    (obs : ∀ u v k l, testMinor (testColumn W e o) u v k l = ρ * testMinor W u v k l) :
    ρ = ((𝟙 + 𝟙) * (𝟙 + 𝟙)) * (𝟙 + 𝟙) ∧
    (∃ A B C D : X → F, ∀ u k, W u k = A u * B k + C u * D k) := by
  obtain ⟨f,g,n⟩ := rival_pivot hit live
  have eq := rival_eight hit n (obs e f o g)
  refine ⟨eq,fun u => W u o,W e,fun u => Fld.inv (testMinor W e f o g) * testMinor W e u o g,
    testMinor W e f o,?_⟩
  intro u k
  have step := obs u f k g
  rw [eq] at step
  have h := rival_residual hit step
  apply ClaudeModel.mul_cancel n
  dsimp only
  rw [mulD,← mulA (testMinor W e f o g) (_ * testMinor W e u o g),
    ← mulA _ (Fld.inv _),mulI n,one_mul,← h]
  fring

/-- Expansion before introducing any coordinates. -/
theorem rival_expand (W : X → X → F) (x y u v k l : X) :
    testMinor (testColumn W x y) u v k l =
      ((𝟙 + W x y) * (𝟙 + W x y)) *
      (testMinor W u v k l + (W u y * testMinor W x v k l + W v y * testMinor W u x k l)) := by
  let t := 𝟙 + W x y
  unfold testMinor testColumn
  change (t * _) * (t * _) + -((t * _) * (t * _)) = (t * t) * _
  fring

theorem rival_two (pair : ∃ A B C D : X → F, ∀ u k, W u k = A u * B k + C u * D k) (x y u v k l : X) :
    W u y * testMinor W x v k l + W v y * testMinor W u x k l =
      W x y * testMinor W u v k l := by
  obtain ⟨A,B,C,D,h⟩ := pair
  unfold testMinor
  rw [h u y,h x k,h v l,h x l,h v k,h v y,h u k,h u l,h x y]
  fring

/-- A single successful comparison at one unit contact selects the
    exponent at every cell, including those where the shift vanishes. -/
theorem rival_cubic (pair : ∃ A B C D : X → F, ∀ u k, W u k = A u * B k + C u * D k) :
    ∀ x y u v k l, testMinor (testColumn W x y) u v k l =
      (((𝟙 + W x y) * (𝟙 + W x y)) * (𝟙 + W x y)) * testMinor W u v k l := by
  intro x y u v k l
  rw [rival_expand,rival_two pair]
  rw [mulA ((𝟙 + W x y) * (𝟙 + W x y)),Fld.add_mul 𝟙 (W x y) (testMinor W u v k l),one_mul]

#print axioms rival_rank
#print axioms rival_expand
#print axioms rival_two
#print axioms rival_cubic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

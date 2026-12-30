import RHBareClosure
import RHCancelClosure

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

/-- Scalar interpretation of the two crossed products. -/
noncomputable def testMinor (W : X → X → F) (u v k l : X) :=
  W u k * W v l + -(W u l * W v k)

/-- Read the changed columns against the old probes. -/
noncomputable def testColumn (W : X → X → F) (x y u k : X) :=
  (𝟙 + W x y) * (W u k + W u y * W x k)

/-- Any nonvanishing comparison supplies a second row and column
    through the specified contact. Neither is chosen in advance. -/
theorem rival_pivot (hit : W e o = 𝟙) (live : testMinor W u v k l ≠ 𝟘) :
    ∃ f g, testMinor W e f o g ≠ 𝟘 := by
  have eq {x y : X} (z : testMinor W e x o y = 𝟘) : W x y = W x o * W e y := by
    unfold testMinor at z
    rw [hit,one_mul,mulC (W e y)] at z
    exact ClaudeModel.add_right_cancel (z.trans (Fld.addN _).symm)
  rcases Fld.dec (testMinor W e u o k) 𝟘 with a|a
  · rcases Fld.dec (testMinor W e u o l) 𝟘 with b|b
    · rcases Fld.dec (testMinor W e v o k) 𝟘 with c|c
      · rcases Fld.dec (testMinor W e v o l) 𝟘 with d|d
        · apply False.elim
          apply live
          unfold testMinor
          rw [eq a,eq b,eq c,eq d]
          fring
        exact ⟨v,l,d⟩
      exact ⟨v,k,c⟩
    exact ⟨u,l,b⟩
  exact ⟨u,k,a⟩

theorem rival_eight (hit : W e o = 𝟙) (live : testMinor W e f o g ≠ 𝟘)
    (obs : testMinor (testColumn W e o) e f o g = ρ * testMinor W e f o g) :
    ρ = ((𝟙 + 𝟙) * (𝟙 + 𝟙)) * (𝟙 + 𝟙) := by
  apply ClaudeModel.mul_cancel live
  rw [mulC _ ρ,← obs,mulC (testMinor W e f o g)]
  unfold testMinor testColumn
  rw [hit]
  fring

/-- The comparisons using just the second row and column imply
    a division-free reconstruction of every entry. -/
theorem rival_residual (hit : W e o = 𝟙)
    (obs : testMinor (testColumn W e o) u f k g =
      (((𝟙 + 𝟙) * (𝟙 + 𝟙)) * (𝟙 + 𝟙)) * testMinor W u f k g) :
    testMinor W e f o g * (W u k + -(W u o * W e k)) =
    testMinor W e u o g * testMinor W e f o k := by
  let t := (𝟙 : F) + 𝟙
  have diff :
      (t * t) * (testMinor W e f o g * (W u k + -(W u o * W e k))) =
      (t * t) * (testMinor W e u o g * testMinor W e f o k) +
      ((t * t * t) * testMinor W u f k g + -testMinor (testColumn W e o) u f k g) := by
    unfold testMinor testColumn
    rw [hit]
    unfold t
    fring
  change testMinor (testColumn W e o) u f k g = (t * t * t) * _ at obs
  rw [obs,addN,add0] at diff
  exact ClaudeModel.mul_cancel (ClaudeModel.mul_ne Double.double_nonzero Double.double_nonzero) diff

#print axioms testMinor
#print axioms testColumn
#print axioms rival_pivot
#print axioms rival_eight
#print axioms rival_residual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

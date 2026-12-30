import BYyMatch
import BYyFour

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

/-- The intersection list and the finite exclusion precede the paths,
    endpoints and observed outputs. All four changes use one stride. -/
theorem byy_spectrum (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (first : BCuList Q e o A B i F) (second : BCuList Q e o A B j R)
    (sum : IntrinsicSum Q i j k) :
    ∃ q J, BCuList Q e o A B q J ∧ (∀ x y, J x y ↔ F x y ∧ R x y) ∧
      (SameRow Q q o ↔ ∀ x y, F x y → ¬ R x y) ∧
      BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
        ∀ G g H, BORepeat Q e o (BUCoeff Q e o A B h) k G → am_mul Q e o p h g →
          BORepeat Q e o (BUCoeff Q e o A B g) k H →
          BYyCopies Q e o A B p k (fun _ _ => False) G H k ∧
          BYyCopies Q e o A B p k F G H j ∧ BYyCopies Q e o A B p k R G H i ∧
          BYyCopies Q e o A B p k (fun x y => F x y ∨ R x y) G H q ∧
          BYyFour Q e o A B p k F R G H q ∧
          (∀ δ, BYyChange Q e o A B p k (fun x y => F x y ∨ R x y) G H p δ ↔ SameRow Q δ q) ∧
          (BYyHit Q e o A B p k (fun x y => F x y ∨ R x y) G ↔ SameRow Q q o)) := by
  obtain ⟨s,q,I,J,all,both,un,meet,sk,apart⟩ := byy_pair w first second sum
  have hq := bsg_length both
  have left := byy_list w hA hB mask nh (bsg_length second) first sum
  have other := byy_list w hA hB mask nh (bsg_length first) second (an_swap w sum)
  have union := byy_list w hA hB mask nh hq all sk
  refine ⟨q,J,both,meet,apart,bv_map (bv_join w left (bv_join w other union)) ?_⟩
  rintro p hp ⟨⟨keep,a⟩,⟨_,b⟩,_,c⟩
  refine ⟨keep,?_⟩
  intro G g H path ph right
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have empty := byy_empty w hA hB mask path hp keep ph right
  have l := a G g H path ph right
  have r := b G g H path ph right
  have copies := byy_congr un (c G g H path ph right)
  exact ⟨empty,l,r,copies,byy_four w data hp sum empty l r copies,
    byy_at w hA hB mask path hp hq copies,
    (byy_probe w hA hB mask nh path hp keep ph right hq copies).1⟩

#print axioms byy_spectrum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BYySpectrum
import BYyRange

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

/-- Compare the two lists and the first one repeated, keeping every
    other input fixed. The prime tests disagree while the square tests
    agree, regardless of which square verdict holds. -/
theorem byy_separate (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) k G)
    (first : BCuList Q e o A B i F) (second : BCuList Q e o A B i R)
    (ni : ¬ SameRow Q i o) (sum : IntrinsicSum Q i i k)
    (apart : ∀ x y, F x y → ¬ R x y) :
    BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
      BYyHit Q e o A B p k (fun x y => F x y ∨ R x y) G ∧
      ¬ BYyHit Q e o A B p k (fun x y => F x y ∨ F x y) G ∧
      (BYySmall Q e o (BMvRead Q e o A B p k (fun x y => F x y ∨ R x y) G) ↔
        BYySmall Q e o (BMvRead Q e o A B p k (fun x y => F x y ∨ F x y) G)) ∧
      ¬ BYyBounded Q e o (BMvRead Q e o A B p k (fun x y => F x y ∨ R x y) G) ∧
      ¬ BYyBounded Q e o (BMvRead Q e o A B p k (fun x y => F x y ∨ F x y) G)) := by
  obtain ⟨q,_,_,_,one,diff⟩ := byy_spectrum w hA hB mask nh first second sum
  obtain ⟨m,_,_,_,two,same⟩ := byy_spectrum w hA hB mask nh first first sum
  have nm : ¬ SameRow Q m o := fun mo => ni ((byy_zero w first).mpr
    (fun x y xy => two.mp mo x y xy xy))
  refine bv_map (bv_join w (byy_range w hA hB mask nh path) (bv_join w diff same)) ?_
  rintro p hp ⟨⟨keep,test⟩,⟨_,left⟩,_,right⟩
  obtain ⟨g,_,ph⟩ := cd_mul w hp.1 ((bu_mask w hA hB).2 h mask).1
  obtain ⟨H,other⟩ := bo_supply (F:=BUCoeff Q e o A B g)
    (bo_layer w (bu_reading w hA hB mask).1 path).1
  obtain ⟨_,_,_,_,_,atq,hit⟩ := left G g H path ph other
  obtain ⟨_,_,_,_,_,atm,miss⟩ := right G g H path ph other
  obtain ⟨_,_,⟨_,_,_,_,_,_,_,a,_⟩,_⟩ := (atq q).mpr am_refl
  obtain ⟨_,_,⟨_,_,_,_,_,_,_,b,_⟩,_⟩ := (atm m).mpr am_refl
  exact ⟨keep,hit.mpr (one.mpr apart),fun yes => nm (miss.mp yes),
    (test _ _ _ a).trans (test _ _ _ b).symm,
    byy_peak w hA hB mask nh path hp a,byy_peak w hA hB mask nh path hp b⟩

#print axioms byy_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

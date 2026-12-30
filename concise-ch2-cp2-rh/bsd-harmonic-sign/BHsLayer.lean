import BHsRelative
import BHsBand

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

/-- Existence of joint readings, independently of any fading. -/
theorem bhs_read (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) :
    ∃ l z a, rc_count Q e o l ∧ ¬ SameRow Q l o ∧ BACovers Q e o n l ∧
      BOTotal Q e o (BSpSlice Q e o G l) n z ∧
      BOTotal Q e o (BSpSlice Q e o (BSmSize Q e o G) l) n a := by
  obtain ⟨l,hl,nl,cover⟩ := count_common_multiple w hn
  obtain ⟨z,hit⟩ := bcn_average_read w data hn cover
  obtain ⟨a,size⟩ := bcn_average_read w (bmag_size_data w data) hn cover
  exact ⟨l,z,a,hl,nl,cover,hit,size⟩

/-- Removing any fixed finite prime support preserves this necessary
    cancellation of the immediately preceding row. -/
theorem bhs_layer (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j) (fade : BOFades Q e o (BUCoeff Q e o A B h) j)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BHsRelative Q e o G ∧ BHsRelative Q e o (BSpRough Q e o t G) := by
  have src := (bu_reading w hA hB mask).1
  obtain ⟨hi,data⟩ := bo_layer w src path
  have next := (bo_replace w src src (fun n _ _ hn nn => src.2.2 n n _ _ hn nn am_refl)
    (bo_more path ij) am_refl).mp fade
  have out := bsp_rough_data w data ht nt
  have step : IntrinsicSum Q o e e := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have early := (bsl_layer w hA hB mask path ht nt (j := e)).mpr
    ⟨_,bo_more (bo_begin am_refl) step,next⟩
  have rest := (bo_replace w out out (fun n _ _ hn nn => out.2.2 n n _ _ hn nn am_refl)
    (bo_more (bo_begin am_refl) step) am_refl).mp early
  obtain ⟨s,hs,ns,family⟩ := bmd_family w hA hB mask nh ht nt hi
  obtain ⟨plain,rough⟩ := family i G path (bo_inside w)
  exact ⟨bhs_relative w data plain hs ns next,bhs_relative w out rough hs ns rest⟩

#print axioms bhs_read
#print axioms bhs_layer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

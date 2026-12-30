import BIvReturn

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

/-- The old test reads p copies of its period through p t. A new
    prime removes exactly one copy at spacing p. -/
theorem bop_density (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (pt : am_mul Q e o p t n)
    (base : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t x)
    (next : BOScan Q e o (BSpRough Q e o n (BAOnes Q e)) o n y) :
    (CountDvd Q e o p t → am_mul Q e o p x y) ∧
    (¬ CountDvd Q e o p t → ∀ r, IntrinsicSum Q r e p → am_mul Q e o r x y) := by
  have hn := count_mul w hp.1 ht pt
  have old := bsp_rough_data w (ba_ones w) ht nt
  obtain ⟨z,full⟩ := bo_exists w old (rc_null am_refl) hn
  have px := bds_period w ht nt hp.1 pt base full
  constructor
  · intro div
    have yz := bo_forward w old (bsp_rough_dup w (ba_ones w) hp ht pt div) next full
    exact am_move w px am_refl am_refl (am_rev yz)
  intro miss r rp
  have out := bsp_rough_data w (ba_ones w) hn (aq_live w pt hp.2.1 nt)
  have stride := bk_stride w old hp.1 hp.2.1
  obtain ⟨a,spaced⟩ := bo_exists w stride (rc_null am_refl) hn
  have ax := bk_same w old (bds_stride w old hp.1 hp.2.1 ht pt spaced) base
  have ya := bsp_diff_scan w stride out (bds_cut w hp ht pt miss) full spaced next
  have xy := (ag_rows w ax am_refl am_refl).mp (an_swap w ya)
  have er := an_swap w rp
  obtain ⟨b,rx,_⟩ := am_total w (az_diff_axis w am_unit (ad_axis w pt) er) x
  have xb := ad_right w (an_group w) er am_one_left rx px
  exact am_move w rx am_refl am_refl ((an_group w).cancel xb xy am_refl)

#print axioms bop_density
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

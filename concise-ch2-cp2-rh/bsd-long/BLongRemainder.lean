import BLongTailPrefix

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

/-- Division by the stride leaves the excess above the cut, scaled
    by that stride, within one stride of the horizontal displacement. -/
theorem blong_remainder (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hd : rc_count Q e o d) (hi : rc_count Q e o i)
    (dr : am_mul Q e o d r m) (mi : IntrinsicSum Q m i n)
    (div : CountDivision Q e o d n q a)
    (scan : BOScan Q e o (BLongAfter Q e o r) o q u)
    (du : am_mul Q e o d u z) :
    ∃ b, rc_count Q e o b ∧ Within Q e o b d ∧ IntrinsicSum Q z b i := by
  obtain ⟨hq,ha,⟨s,hs,_,as'⟩,p,dq,pa⟩ := div
  have ad : Within Q e o a d := ⟨s,hs,as'⟩
  obtain ⟨j,hj,rj|qj⟩ := rc_distance w hr hq
  · have ru := blong_excess w hr hj rj scan
    exact ⟨a,ha,ad,an_swap w (az_difference w pa mi (ag_distrib w ru dr du dq))⟩
  have qr : Within Q e o q r := ⟨j,hj,qj⟩
  have data := blong_after w hr
  have uo := blong_empty_prefix w scan qr (fun k t hk nk kr hit =>
    data.2.2 k k t o hk nk am_refl hit (.inl ⟨kr,am_refl⟩))
  obtain ⟨b,pi⟩ := (an_group w).reversible.toProbeSum.total p i
  have ia := be_skip w (an_swap w pi) (an_swap w pa)
    (bds_harmonic_add w (be_mono w hd qr dq dr) (bo_inside w) pi mi)
  exact ⟨i,hi,within_trans w ia ad,
    an_swap w ((rc_add_zero w ((am_zero w du).mpr (.inr uo))).mpr am_refl)⟩

/-- A count within d below y differs by at most d from y. -/
theorem blong_below (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (ad : Within Q e o a d)
    (xa : IntrinsicSum Q x a y) : BCnGap Q e o x y d := by
  obtain ⟨z,az⟩ := (an_group w).reversible.onto a o
  exact ⟨z,defect_assoc w xa az ((rc_add_zero w am_refl).mpr am_refl),a,ha,ad,.inr az⟩

/-- The scaled increase is close to both adjacent inputs. Their
    sum is the exact increment of the square. -/
theorem blong_increment (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (ha : rc_count Q e o a) (ad : Within Q e o a d)
    (xa : IntrinsicSum Q x a y) (iy : IntrinsicSum Q i e y)
    (xx : IntrinsicSum Q x x v) (ij : IntrinsicSum Q i y u)
    (dd : IntrinsicSum Q d d p) : BCnGap Q e o v u p := by
  refine bcn_gap_add w ?_ (blong_below w ha ad xa) xx ij dd
  rcases rc_cases ha with ao|⟨b,hb,ba⟩
  · exact ⟨e,(ag_rows w am_refl am_refl (am_rev ((rc_add_zero w ao).mp xa))).mp iy,
      e,count_one w,be_pos w hd nd,.inl am_refl⟩
  obtain ⟨j,xb⟩ := (an_group w).reversible.toProbeSum.total x b
  have ji := rc_injective w (defect_assoc w xb ba xa) iy am_refl
  exact blong_below w hb (within_trans w ⟨e,count_one w,ba⟩ ad)
    ((ag_rows w am_refl am_refl ji).mp xb)

#print axioms blong_remainder
#print axioms blong_below
#print axioms blong_increment
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

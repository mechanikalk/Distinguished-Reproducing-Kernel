import AbcCoverage
import AbcCeilingPower

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {F B H R W U T A Y : X}

/-- Compare cardinality with the height interval, even though different
    exponents, and different summands at one height, can occur. -/
def AbcSparse (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ L, rc_count Q e o L →
    ∃ z, rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
      ∀ Y, rc_count Q e o Y → Smaller Q e o z Y →
        ∃ W T, rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ am_mul Q e o L W T ∧
          Smaller Q e o T Y ∧ AbcAtMost Q e o W (AbcRange Q e o Y Y) ∧
          ∀ k, rc_count Q e o k → AbcAtMost Q e o W (AbcFailure Q e o k Y)

/-- All strict exceptions at all indices are contained in one
    range. The radical ceiling here is independent of the exponent. -/
theorem abc_failure_range (w : rw_marked Q e o f M D P)
    (cap : AbcAtMost Q e o W (AbcRange Q e o Y Y)) :
    ∀ k, rc_count Q e o k → AbcAtMost Q e o W (AbcFailure Q e o k Y) := by
  intro k _
  refine abc_fewer cap ?_
  rintro a b c ⟨n,r,l,x,y,point,cY,kl,cx,ry,yx⟩
  obtain ⟨g,hg,_,rg⟩ := abc_power_exception w point kl cx ry yx
  exact ⟨n,r,point,cY,within_trans w ⟨g,hg,rg⟩ cY⟩

/-- The first base reaching Y exceeds every base whose hth power
    falls short of Y. -/
theorem abc_radix_after (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (hA : rc_count Q e o A) (eA : Smaller Q e o e A)
    (az : rpow_at Q e o A h z) (hY : rc_count Q e o Y) (zY : Smaller Q e o z Y) :
    ∃ B, AbcRadix Q e o h Y B ∧ Smaller Q e o A B := by
  have aZ := abc_radix_bound w nh hA (abc_digits_base_live w eA) az
  obtain ⟨j,hj,_,ej⟩ := eA
  have eY := (abc_order w hY (count_one w)).resolve_left
    (fun Ye => read_no_back w zY (within_trans w Ye (within_trans w ⟨j,hj,ej⟩ aZ)))
  obtain ⟨B,rad⟩ := abc_radix_exists w hh nh hY eY
  exact ⟨B,rad,(abc_order w rad.1 hA).resolve_left
    (fun ba => read_no_back w zY ((abc_radix_iff w rad hA az).mp ba))⟩

/-- Choose the base and threshold once, independently of the objects
    to be encoded. Both count arguments use this same rounding step. -/
theorem abc_ceiling_room (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e F) (hd : rc_count Q e o d)
    (hh : rc_count Q e o h) (hk : rc_count Q e o k) (kh : Smaller Q e o k h)
    (L : X) (hL : rc_count Q e o L) :
    ∃ z, rc_count Q e o z ∧ (¬ SameRow Q z o) ∧
      ∀ Y, rc_count Q e o Y → Smaller Q e o z Y →
        ∃ B H W T, rc_count Q e o B ∧ Smaller Q e o F B ∧ Smaller Q e o d B ∧
          rpow_at Q e o B h H ∧ Within Q e o Y H ∧ rpow_at Q e o B k W ∧
          rc_count Q e o W ∧ (¬ SameRow Q W o) ∧ am_mul Q e o L W T ∧ Smaller Q e o T Y := by
  have hF := rc_succ (count_one w) two
  have nF := roc_live w (count_one w) two
  have nh : ¬ SameRow Q h o := fun ho =>
    read_no_back w kh ⟨k,hk,an_swap w ((rc_add_zero w ho).mpr am_refl)⟩
  obtain ⟨U,fk,hU,_,_⟩ := abc_power w hF nF hk
  obtain ⟨m,hm,lu⟩ := cd_mul w hL hU
  obtain ⟨A,hA,FA,dA,mA⟩ := abc_base_above w two hd hm
  have eA := (abc_slot_split w hA (count_one w) (count_one w) two FA).1
  obtain ⟨z,az,hz,nz,_⟩ := abc_power w hA (abc_digits_base_live w eA) hh
  refine ⟨z,hz,nz,?_⟩
  intro Y hY zY
  obtain ⟨B,rad,AB⟩ := abc_radix_after w hh nh hA eA az hY zY
  have hB := rad.1
  have lift {i : X} (hi : rc_count Q e o i) (iA : Smaller Q e o i A) :
      Smaller Q e o i B := by
    obtain ⟨g,hg,_,ig⟩ := iA
    exact (abc_order w hB hi).resolve_left
      (fun bi => read_no_back w AB (within_trans w bi ⟨g,hg,ig⟩))
  obtain ⟨W,bw,hW,nW,_⟩ := abc_power w hB (abc_digits_base_live w rad.2.1) hk
  obtain ⟨T,_,lw⟩ := cd_mul w hL hW
  have ty := abc_ceiling_power w two hk kh rad bw fk hL lu (lift hm mA) lw
  obtain ⟨_,_,H,_,_,_,bh,_,yH⟩ := rad.2.2
  exact ⟨B,H,W,T,hB,lift hF FA,lift hd dA,bh,yH,bw,hW,nW,lw,ty⟩

/-- A strict saving in the exponents gives arbitrary relative savings
    at every sufficiently large height, between exact powers as well. -/
theorem abc_sparse_of_width (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e F) (hd : rc_count Q e o d)
    (hh : rc_count Q e o h) (hk : rc_count Q e o k) (kh : Smaller Q e o k h)
    (all : ∀ B H W, rc_count Q e o B → Smaller Q e o F B → Smaller Q e o d B →
      rpow_at Q e o B h H → rpow_at Q e o B k W → AbcAtMost Q e o W (AbcRange Q e o H H)) :
    AbcSparse Q e o := by
  intro L hL
  obtain ⟨z,hz,nz,room⟩ := abc_ceiling_room w two hd hh hk kh L hL
  refine ⟨z,hz,nz,?_⟩
  intro Y hY zY
  obtain ⟨B,H,W,T,hB,FB,dB,bh,yH,bw,hW,nW,lw,ty⟩ := room Y hY zY
  have big := all B H W hB FB dB bh bw
  have small : AbcAtMost Q e o W (AbcRange Q e o Y Y) := by
    refine abc_fewer big ?_
    rintro a b c ⟨n,r,point,cY,rY⟩
    exact ⟨n,r,point,within_trans w cY yH,within_trans w rY yH⟩
  exact ⟨W,T,hW,nW,lw,ty,small,abc_failure_range w small⟩

#print axioms AbcSparse
#print axioms abc_failure_range
#print axioms abc_radix_after
#print axioms abc_ceiling_room
#print axioms abc_sparse_of_width
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

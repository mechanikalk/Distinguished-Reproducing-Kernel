import AbcCensus
import AbcLabelBound
import AbcWidthCutoff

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

variable {F B H R W U K : X}

/-- Membership depends only on the original sum and the two ceilings. -/
def AbcRange (Q : X → X → Prop) (e o H R a b c : X) : Prop :=
  ∃ n r, AbcPoint Q e o a b c n r ∧ Within Q e o c H ∧ Within Q e o r R

/-- The strict test in the uniform height problem at k. -/
def AbcFailure (Q : X → X → Prop) (e o k H a b c : X) : Prop :=
  ∃ n r l x y, AbcPoint Q e o a b c n r ∧ Within Q e o c H ∧
    IntrinsicSum Q k e l ∧ rpow_at Q e o c k x ∧ rpow_at Q e o r l y ∧ Smaller Q e o y x

theorem abc_base_above (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e F) (hd : rc_count Q e o d)
    (hx : rc_count Q e o x) :
    ∃ B, rc_count Q e o B ∧ Smaller Q e o F B ∧ Smaller Q e o d B ∧ Smaller Q e o x B := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hF := rc_succ (count_one w) two
  obtain ⟨i,dx⟩ := plus d x
  obtain ⟨j,Fi⟩ := plus F i
  obtain ⟨B,je⟩ := plus j e
  have hi := count_add w hd hx dx
  have hj := count_add w hF hi Fi
  have hB := rc_succ hj je
  have jB : Smaller Q e o j B := ⟨e,count_one w,am_one_live w,je⟩
  obtain ⟨FB,iB⟩ := abc_slot_split w hB hF hi Fi jB
  exact ⟨B,hB,FB,abc_slot_split w hB hd hx dx iB⟩

/-- A common alphabet, encoder and cardinal bound. A listing does
    not need to provide any auxiliary factorization. -/
def AbcCoverage (Q : X → X → Prop) (e o B l F H R W : X) : Prop :=
  (∀ a b c, AbcRange Q e o H R a b c → ∃ j, rc_count Q e o j ∧ Smaller Q e o j W ∧
    AbcLabel Q e o B l F a b c j) ∧
  (∀ a b c A E C i j, AbcLabel Q e o B l F a b c i → AbcLabel Q e o B l F A E C j →
    SameRow Q i j → SameRow Q a A ∧ SameRow Q b E ∧ SameRow Q c C) ∧
  AbcAtMost Q e o W (AbcRange Q e o H R)

theorem abc_coverage (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (hp : rc_count Q e o p) (hq : rc_count Q e o q)
    (span : AbcSpan Q e o l p q h u d k)
    (two : IntrinsicSum Q e e F) (hB : rc_count Q e o B)
    (FB : Smaller Q e o F B) (dB : Smaller Q e o d B)
    (bh : rpow_at Q e o B h H) (br : rpow_at Q e o B u R) (bw : rpow_at Q e o B k W) :
    AbcCoverage Q e o B l F H R W := by
  have cover : ∀ a b c, AbcRange Q e o H R a b c → ∃ j, rc_count Q e o j ∧
      Smaller Q e o j W ∧ AbcLabel Q e o B l F a b c j := by
    rintro a b c ⟨n,r,point,cH,rR⟩
    exact abc_label_bound w point hl nl hp hq span two hB FB dB bh br bw cH rR
  exact ⟨cover,fun _ _ _ _ _ _ _ _ => abc_label_decode w hB two,
    abc_label_count w hB two (abc_power_count w hB bw) cover⟩

theorem abc_count_failure (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e K)
    (hB : rc_count Q e o B)
    (bh : rpow_at Q e o B h H) (br : rpow_at Q e o B u R)
    (cross : ∀ v, am_mul Q e o h k v → am_mul Q e o u K v)
    (cap : AbcAtMost Q e o W (AbcRange Q e o H R)) :
    AbcAtMost Q e o W (AbcFailure Q e o k H) := by
  refine abc_fewer cap ?_
  rintro a b c ⟨n,r,L,x,y,point,cH,kL,cx,ry,yx⟩
  have rK := rpow_move w ry am_refl ((an_group w).single kL kl) am_refl
  exact ⟨n,r,point,cH,abc_cutoff_bound w point hk kl cx rK yx hB bh br cH cross⟩

#print axioms AbcRange
#print axioms AbcFailure
#print axioms abc_base_above
#print axioms AbcCoverage
#print axioms abc_coverage
#print axioms abc_count_failure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

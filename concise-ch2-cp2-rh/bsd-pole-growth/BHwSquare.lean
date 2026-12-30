import BHwHigh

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
variable {E₀ : X → Prop}

/-- Observe both totals on the same square. The original one fits
    inside n² while the other exceeds k copies of the prime contribution. -/
def BHwPeaks (Q : X → X → Prop) (e o h : X) (G H : X → X → Prop) : Prop :=
  ∀ k c, rc_count Q e o k → rc_count Q e o c →
    ∃ r n x y u a v, rc_count Q e o r ∧ ¬ SameRow Q r o ∧ Within Q e o c r ∧
      am_mul Q e o r r n ∧ BOTotal Q e o (BODiv Q e o G) n x ∧
      BOTotal Q e o (BODiv Q e o H) n y ∧ BOTotal Q e o (BODiv Q e o (BPgUnit Q e o h)) n u ∧
      am_mul Q e o n n a ∧ Box Q e o x a ∧ Within Q e o a u ∧
      am_mul Q e o k u v ∧ Smaller Q e o v y

theorem bhw_square (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (prime : CountPrime Q e o d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ij : IntrinsicSum Q i e j)
    (jl : Within Q e o j l) (fade : BOFades Q e o (BUCoeff Q e o A B h) l)
    (hc : rc_count Q e o c) :
    ∃ r n x y u a, rc_count Q e o r ∧ ¬ SameRow Q r o ∧ Within Q e o c r ∧
      am_mul Q e o r r n ∧ BOTotal Q e o (BODiv Q e o G) n x ∧
      BOTotal Q e o (BODiv Q e o (BHwCut Q e o A B h d i G)) n y ∧
      BOTotal Q e o (BODiv Q e o (BPgUnit Q e o h)) n u ∧
      am_mul Q e o n n a ∧ Box Q e o x a ∧ Within Q e o a u := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have dst := (bhw_rows w hA hB mask nh prime path).1
  have ho : rc_count Q e o o := rc_null am_refl
  obtain ⟨b,hb,grow⟩ := bpg_growth w hh nh (count_one w)
  obtain ⟨t,ht,bt,ct⟩ := bzk_gather w hb hc
  obtain ⟨r,n,hr,nr,tr,rr,small⟩ := bsq_windows w hA hB mask nh path ij jl fade
    e t (count_one w) (am_one_live w) ht
  have hn := count_mul w hr hr rr
  obtain ⟨x,full⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w src)) ho hn
  obtain ⟨y,rest⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w dst)) ho hn
  obtain ⟨u,unit⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w (bpg_unit w hh))) ho hn
  obtain ⟨a,_,nn⟩ := cd_mul w hn hn
  have bn := within_trans w bt (within_trans w tr (count_square_bound w hr rr))
  exact ⟨r,n,x,y,u,a,hr,nr,within_trans w ct tr,rr,full,rest,unit,nn,
    small x x a full am_one_left nn,grow n u a a hn bn unit nn am_one_left⟩

/-- No fading assumption is needed to detect a direction at one crossing. -/
theorem bhw_above (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (hn : rc_count Q e o n)
    (full : BOTotal Q e o (BODiv Q e o G) n x)
    (rest : BOTotal Q e o (BODiv Q e o (BHwCut Q e o A B h d i G)) n y)
    (box : Box Q e o x a) (au : Within Q e o a u) (uy : Smaller Q e o u y) :
    BUIndependent Q e o A B e := by
  refine bhw_detect w hA hB mask nh two prime path hn full rest ?_
  intro xy
  obtain ⟨v,hv,xv⟩ := within_trans w (bk_upper w box) au
  exact read_no_back w uy ⟨v,hv,(ag_rows w xy am_refl am_refl).mp xv⟩

#print axioms BHwPeaks
#print axioms bhw_square
#print axioms bhw_above
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BKrEscape
import BCdForced
import BKrOften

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

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Keep the actual complementary sum. At arbitrarily late endpoints,
    if that layer or a later one fades, this sum cancels its column to within
    one square and fails even a prescribed multiple of the square with
    the marked column. This needs no decision of independence. -/
theorem bkr_mixed (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (walk : BORepeat Q e o G j H)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (hk : rc_count Q e o k) (band : BKrBand Q e o G H t g k)
    (growth : ∀ k, rc_count Q e o k → ∃ b, rc_count Q e o b ∧
      ∀ n x y u z p, rc_count Q e o n → Within Q e o b n →
        BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x →
        BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y →
        am_mul Q e o n n u → am_mul Q e o k u z → IntrinsicSum Q x z p → Within Q e o p y) :
    ∀ a c q l, IntrinsicSum Q i j a → IntrinsicSum Q a e c → IntrinsicSum Q c e q → Within Q e o q l →
    BOFades Q e o (BUCoeff Q e o A B h) l →
    ∀ m b, rc_count Q e o m → rc_count Q e o b →
    ∃ n y z r u v a c, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y ∧
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwCut Q e o A B h d i G)))) n z ∧
      BCdRest Q e o t (BODiv Q e o H) n r ∧
      BOTotal Q e o (BODiv Q e o (BSpRough Q e o t (BODiv Q e o H))) n a ∧
      IntrinsicSum Q y r a ∧ IntrinsicSum Q z r c ∧
      am_mul Q e o n n u ∧ am_mul Q e o m u v ∧ Box Q e o a u ∧ ¬ Box Q e o c v := by
  intro a c q l ia ac cq ql fade m b hm hb
  have base := (bu_reading w hA hB mask).1
  have here := bsp_join w path walk ia
  have hH := (bo_layer w base here).2
  have data := (bo_layer w base (bo_more here ac)).2
  have often := bkr_often w hA hB mask nh (bo_more here ac) ht nt cq ql fade
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨k',me⟩ := plus m e
  obtain ⟨n,y,z,u,v',p,hn,nn,bn,small,last,marked,nu,ku,yp,out⟩ :=
    bkr_escape w hA hB mask nh two prime path hH ht nt hg ng hk band growth often k' b (rc_succ hm me) hb
  obtain ⟨r,rest⟩ := bcd_rest w data ht nt hn
  obtain ⟨a,y',full,part,yr⟩ := bcd_parts w data ht nt hn rest
  have dst := bnp_only w (bsp_rough_data w data ht nt)
  have yy := (bo_sum_data w (bo_sum_data w (bo_repeat_data w dst))).2.2
    n n y' y hn nn am_refl part last
  have ya := (ag_rows w yy am_refl am_refl).mp yr
  have box := small a u full nu
  obtain ⟨c,zr⟩ := plus z r
  obtain ⟨v,_,mu⟩ := cd_mul w hm (count_mul w hn hn nu)
  refine ⟨n,y,z,r,u,v,a,c,hn,nn,bn,last,marked,rest,full,ya,zr,nu,mu,box,?_⟩
  intro near
  exact out (bq_box_diff w near box (an_swap w (bp_swap w yp zr ya))
    (ad_right w grp me mu am_one_left ku))

#print axioms bkr_mixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

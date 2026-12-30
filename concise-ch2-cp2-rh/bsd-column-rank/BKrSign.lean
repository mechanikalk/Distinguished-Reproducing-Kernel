import BKrRank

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

/-- At every fixed layer the marked column is eventually more than
    any prescribed number of squares above the later column exactly
    when a first direction exists. Its opposite comparison detects
    the negation, without deciding existence of a point. -/
theorem bkr_sign (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (out : BOData Q e o H)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (hk : rc_count Q e o k) (band : BKrBand Q e o G H t g k)
    (growth : ∀ k, rc_count Q e o k → ∃ b, rc_count Q e o b ∧
      ∀ n x y u z p, rc_count Q e o n → Within Q e o b n →
        BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x →
        BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y →
        am_mul Q e o n n u → am_mul Q e o k u z → IntrinsicSum Q x z p → Within Q e o p y) :
    (BUIndependent Q e o A B e ↔ ∀ m, rc_count Q e o m →
    ∃ b, rc_count Q e o b ∧ ∀ n y z u v p, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o b n →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwCut Q e o A B h d i G)))) n z →
      am_mul Q e o n n u → am_mul Q e o m u v → IntrinsicSum Q y v p → Smaller Q e o p z) ∧
    (¬ BUIndependent Q e o A B e ↔ ∀ m, rc_count Q e o m →
    ∃ b, rc_count Q e o b ∧ ∀ n y z u v p, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o b n →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwCut Q e o A B h d i G)))) n z →
      am_mul Q e o n n u → am_mul Q e o m u v → IntrinsicSum Q z v p → Smaller Q e o p y) := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have ho : rc_count Q e o o := rc_null am_refl
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have src := bnp_only w (bsp_rough_data w data ht nt)
  have dst := bnp_only w (bsp_rough_data w (bo_repeat_data w out) ht nt)
  have rank := bkr_rank w hA hB mask nh two prime path out ht nt hg ng hk band
  have above : BUIndependent Q e o A B e → ∀ m, rc_count Q e o m →
    ∃ b, rc_count Q e o b ∧ ∀ n y z u v p, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o b n →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwCut Q e o A B h d i G)))) n z →
      am_mul Q e o n n u → am_mul Q e o m u v → IntrinsicSum Q y v p → Smaller Q e o p z := by
    intro ind m hm
    obtain ⟨b,hb,large⟩ := growth m hm
    obtain ⟨c,hc,wide⟩ := rank.2.mp ind d prime.1
    obtain ⟨j,hj,bj,cj⟩ := bzk_gather w hb hc
    refine ⟨j,hj,?_⟩
    intro n y z u v p hn nn jn last marked sq mu yv
    obtain ⟨x,first⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w src)) ho hn
    obtain ⟨a,xa⟩ := grp.reversible.onto x y
    obtain ⟨r,xv⟩ := plus x v
    have ry := large n x y u v r hn (within_trans w bj jn) first last sq mu xv
    obtain ⟨l,aa⟩ := plus a a
    obtain ⟨q,ya⟩ := plus y a
    have pq := bds_harmonic_add w (bo_inside w)
      (be_skip w (an_swap w xv) (an_swap w xa) ry) yv ya
    exact bh_then w pq (wide n x y z a l q hn nn (within_trans w cj jn)
      first last marked xa ((ri_double w two).mpr aa) (az_rotate w xa aa ya))
  refine ⟨⟨above,?_⟩,?_,?_⟩
  · intro big
    obtain ⟨b,hb,late⟩ := big o ho
    obtain ⟨n,bn⟩ := plus b e
    have hn := rc_succ hb bn
    obtain ⟨y,last⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w dst)) ho hn
    obtain ⟨z,marked⟩ := bkr_supply w hA hB mask nh prime path ht nt hn
    obtain ⟨u,_,sq⟩ := cd_mul w hn hn
    exact rank.1.mpr ⟨n,y,z,hn,last,marked,late n y z u o y hn (roc_live w hb bn)
      ⟨e,count_one w,bn⟩ last marked sq am_zero_left (grp.reversible.toProbeSum.zero (ra_origin w) y).2⟩
  · intro no m hm
    obtain ⟨l,me⟩ := plus m e
    obtain ⟨b,hb,large⟩ := growth l (rc_succ hm me)
    refine ⟨b,hb,?_⟩
    intro n y z u v p hn nn bn last marked sq mu zv
    obtain ⟨x,first⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w src)) ho hn
    obtain ⟨a,hits,xa⟩ := bkr_loss_split w hA hB mask nh prime path ht nt hn first marked
    have ha := bsz_div_scan w (fun _ _ _ _ => bsz_div_scan w
      (fun _ _ _ _ => bsz_div_scan w (fun _ _ _ _ => bkr_loss_count))) hits
    have az : SameRow Q a o :=
      (rc_cases ha).resolve_right (fun ⟨c,hc,ca⟩ =>
        no (bkr_take w hA hB mask nh two prime path ht nt hn first marked ⟨a,ha,roc_live w hc ca,xa⟩))
    have xv := (ag_rows w (am_rev ((rc_add_zero w az).mp xa)) am_refl am_refl).mp zv
    obtain ⟨r,_,lu⟩ := cd_mul w (rc_succ hm me) (count_mul w hn hn sq)
    obtain ⟨q,pu⟩ := plus p u
    have xr := az_rotate w xv (ad_right w grp me mu am_one_left lu) pu
    exact bh_up w ⟨u,count_mul w hn hn sq,aq_live w sq nn nn,pu⟩ (large n x y u r q hn bn first last sq lu xr)
  intro low ind
  obtain ⟨b,hb,up⟩ := above ind o ho
  obtain ⟨c,hc,down⟩ := low o ho
  obtain ⟨j,hj,bj,cj⟩ := bzk_gather w hb hc
  obtain ⟨n,jn⟩ := plus j e
  have hn := rc_succ hj jn
  have nn := roc_live w hj jn
  have lim : Within Q e o j n := ⟨e,count_one w,jn⟩
  obtain ⟨y,last⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w dst)) ho hn
  obtain ⟨z,marked⟩ := bkr_supply w hA hB mask nh prime path ht nt hn
  obtain ⟨u,_,sq⟩ := cd_mul w hn hn
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨a,ha,_,za⟩ := down n y z u o z hn nn (within_trans w cj lim) last marked sq am_zero_left (zero z).2
  exact read_no_back w (up n y z u o y hn nn (within_trans w bj lim) last marked sq am_zero_left (zero y).2)
    ⟨a,ha,za⟩

#print axioms bkr_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

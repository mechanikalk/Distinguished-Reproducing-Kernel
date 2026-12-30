import BKrSign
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

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Without deciding whether there is a first free point, find
    arbitrarily late endpoints in any cofinal set where the two column readings differ
    by more than a prescribed number of squares. -/
theorem bkr_escape (w : rw_marked Q e o f M D P)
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
        am_mul Q e o n n u → am_mul Q e o k u z → IntrinsicSum Q x z p → Within Q e o p y)
    (often : ∀ b, rc_count Q e o b → ∃ n, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧ C n) :
    ∀ m b, rc_count Q e o m → rc_count Q e o b →
    ∃ n y z u v p, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧ C n ∧
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y ∧
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwCut Q e o A B h d i G)))) n z ∧
      am_mul Q e o n n u ∧ am_mul Q e o m u v ∧ IntrinsicSum Q y p z ∧ ¬ Box Q e o p v := by
  intro m b hm hb
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have ho : rc_count Q e o o := rc_null am_refl
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have src := bnp_only w (bsp_rough_data w data ht nt)
  have dst := bnp_only w (bsp_rough_data w (bo_repeat_data w out) ht nt)
  have cut := (bhw_rows w hA hB mask nh prime path).1
  have mark := bnp_only w (bsp_rough_data w cut ht nt)
  obtain ⟨l,me⟩ := plus m e
  have hl := rc_succ hm me
  obtain ⟨a,ha,large⟩ := growth l hl
  obtain ⟨j,hj,aj,bj⟩ := bzk_gather w ha hb
  obtain ⟨n,hn,nn,lim,good⟩ := often j hj
  obtain ⟨x,first⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w src)) ho hn
  obtain ⟨y,last⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w dst)) ho hn
  obtain ⟨z,marked⟩ := bkr_supply w hA hB mask nh prime path ht nt hn
  obtain ⟨u,hu,sq⟩ := cd_mul w hn hn
  obtain ⟨v,hv,mu⟩ := cd_mul w hm hu
  obtain ⟨p,yp⟩ := grp.reversible.onto y z
  have hy := bo_signed w (bo_sum_data w (bo_repeat_data w dst)) last
  have hz := bo_signed w (bo_sum_data w (bo_repeat_data w mark)) marked
  obtain ⟨r,yr⟩ := grp.reversible.onto y o
  have hp := whole_add w (whole_neg w hy yr) hz
    (az_rotate w (an_swap w yr) yp (grp.reversible.toProbeSum.zero (ra_origin w) p).1)
  rcases bhw_box w hp hv with box|miss
  · obtain ⟨s,_,lu⟩ := cd_mul w hl hu
    obtain ⟨q,xs⟩ := plus x s
    have qy := large n x y u s q hn (within_trans w aj lim) first last sq lu xs
    obtain ⟨c,xu⟩ := plus x u
    obtain ⟨h',pq⟩ := plus p q
    have cv := defect_assoc w xu (an_swap w (ad_right w grp me mu am_one_left lu)) xs
    have cz := within_trans w (bhw_absorb w box cv pq)
      (bds_harmonic_add w (bo_inside w) qy pq (an_swap w yp))
    have ind := bkr_take w hA hB mask nh two prime path ht nt hn first marked
      (bh_up w ⟨u,hu,aq_live w sq nn nn,xu⟩ cz)
    obtain ⟨b',hb',wide⟩ :=
      (bkr_sign w hA hB mask nh two prime path out ht nt hg ng hk band growth).1.mp ind m hm
    obtain ⟨j',hj',bj',bj''⟩ := bzk_gather w hb hb'
    obtain ⟨n',hn',nn',lim',good'⟩ := often j' hj'
    obtain ⟨y',last'⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w dst)) ho hn'
    obtain ⟨z',marked'⟩ := bkr_supply w hA hB mask nh prime path ht nt hn'
    obtain ⟨u',hu',sq'⟩ := cd_mul w hn' hn'
    obtain ⟨v',_,mu'⟩ := cd_mul w hm hu'
    obtain ⟨p',yp'⟩ := grp.reversible.onto y' z'
    obtain ⟨q',yv'⟩ := plus y' v'
    refine ⟨n',y',z',u',v',p',hn',nn',within_trans w bj' lim',good',last',marked',sq',mu',yp',?_⟩
    intro bounded
    exact read_no_back w (wide n' y' z' u' v' q' hn' nn' (within_trans w bj'' lim')
      last' marked' sq' mu' yv') (bds_harmonic_add w (bo_inside w) (bk_upper w bounded) yp' yv')
  exact ⟨n,y,z,u,v,p,hn,nn,within_trans w bj lim,good,last,marked,sq,mu,yp,miss⟩

#print axioms bkr_escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

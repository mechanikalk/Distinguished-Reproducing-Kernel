import BSimAt
import BSimRange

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

/-- The observed prime has one fixed jump on G. After j more
    divisor passes the signed total at multiples of that prime is
    the old jump times the new total plus j copies of that same
    total, both on every prefix through l and on the actual spaced
    scan for either loss. -/
theorem bsim_total (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∀ F b l t s x y z, BSimRange Q e o A B h F G b l t s x y z →
      ∀ c p, rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c → Within Q e o c l →
      CountPrime Q e o p → BVAt Q e o p z c →
      ∀ j H N, BORepeat Q e o G j H → rc_count Q e o N → Within Q e o N l →
      ∃ a v r s d m, G p a ∧ H p v ∧
        BGdJump Q e o (BOTotal Q e o G) p a ∧ BGdJump Q e o (BOTotal Q e o H) p v ∧
        IntrinsicSum Q a j v ∧ BOTotal Q e o H N r ∧
        BOTotal Q e o (fun q z => ∃ t, am_mul Q e o p q t ∧ H t z) N s ∧
        am_mul Q e o a r d ∧ am_mul Q e o j r m ∧ IntrinsicSum Q d m s ∧
        ∀ b₁ a₁ n u, BOrLoss Q e o A B h F G b₁ p a₁ n → BKAt Q e o H n p u →
          ∃ v₁ d₁ m₁, BKAt Q e o (fun q z => ∃ t, am_mul Q e o p q t ∧ H t z) n p v₁ ∧
            am_mul Q e o a u d₁ ∧ am_mul Q e o j u m₁ ∧ IntrinsicSum Q d₁ m₁ v₁ := by
  intro F b l t s x y z range c p hc nc bc cl hp hit j H N more hN Nl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,all⟩ := range
  obtain ⟨_,_,_,_,_,cols⟩ := all c hc nc bc cl
  obtain ⟨_,_,_,_,r,_,_,_,_,lr,cr,_⟩ := (cols p hp).2 ((cols p hp).1.mpr hit)
  have np := (bds_bound w (.inl hp.1) hN).resolve_right (fun pn =>
    read_no_back w lr (within_trans w ⟨c,hc,an_swap w cr⟩ (within_trans w pn Nl)))
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have unit := bk_unit w (bu_start am_refl am_refl) path
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  have facH : BBFactors Q e o H := by
    refine (more (fun _ U => BOData Q e o U ∧ U e e ∧ BBFactors Q e o U)
      (fun _ _ => ⟨data,unit,fac⟩) ?_).2.2
    rintro _ _ U ⟨src,one,law⟩ _
    exact ⟨bo_repeat_data w src,bo_initial w (cd_self w (count_one w)) one,
      bsp_factor_pass w src one law⟩
  obtain ⟨hj,out⟩ := bo_layer w data more
  obtain ⟨a,pa⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨v,pv⟩ := out.1 p hp.1 hp.2.1
  have av := bo_prime w data unit more hp pa pv
  obtain ⟨R,tot⟩ := bo_exists w (bo_sum_data w out) (rc_null am_refl) hN
  obtain ⟨S,col⟩ := bo_exists w (bo_sum_data w (bb_pass_data w out hp.1 hp.2.1))
    (rc_null am_refl) hN
  have a' := am_star_axis w (whole_real w (data.2.1 p a hp.1 hp.2.1 pa))
  obtain ⟨d,ar,_⟩ := am_total w a' R
  obtain ⟨m,jr,_⟩ := am_total w (cd_axis w hj) R
  refine ⟨a,v,R,S,d,m,pa,pv,(bgd_jump w data hp pa).mpr am_refl,
    (bgd_jump w out hp pv).mpr am_refl,av,tot,col,ar,jr,ad_right w (an_group w) av ar jr
      (bsim_scale w out facH hp pv np tot col),?_⟩
  intro b₁ a₁ n u loss obs
  obtain ⟨v₁,scaled⟩ := (bk_at_data w (bb_pass_data w out hp.1 hp.2.1) loss.2.2.1).1 p hp.1 hp.2.1
  obtain ⟨d₁,au,_⟩ := am_total w a' u
  obtain ⟨m₁,ju,_⟩ := am_total w (cd_axis w hj) u
  exact ⟨v₁,d₁,m₁,scaled,au,ju,ad_right w (an_group w) av au ju
    (bsim_at w out facH loss pv obs scaled)⟩

#print axioms bsim_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BKrLossBase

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

/-- Every surviving entry in the loss row is a count. -/
theorem bkr_loss_count (read : BNpOnly Q e o (BSpRough Q e o t (BHwLoss Q e o A B h d)) p x) :
    rc_count Q e o x := by
  rcases read with ⟨_,⟨_,xo⟩|⟨_,loss⟩⟩|⟨_,xo⟩
  · exact rc_null xo
  · exact bhw_count loss
  exact rc_null xo

/-- The exclusion needed for many marked hits may be larger than the
    given one. Pay for that finite change once in the unit scan. -/
theorem bkr_loss_growth (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (ind : BUIndependent Q e o A B e) (hk : rc_count Q e o k) :
    ∃ b, rc_count Q e o b ∧ ∀ n u v z, rc_count Q e o n → Within Q e o b n →
      BOTotal Q e o (BODiv Q e o (BPgUnit Q e o t)) n u →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwLoss Q e o A B h d)))) n v →
      am_mul Q e o k u z → Within Q e o z v := by
  have data := bnp_only w (bsp_rough_data w (bhw_data w hA hB mask nh prime) ht nt)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,kk⟩ := plus k k
  have hm := count_add w hk hk kk
  obtain ⟨s,hs,ns,_,large⟩ := bhw_many w hA hB mask nh two prime ind hm
  obtain ⟨q,hq,ts⟩ := cd_mul w ht hs
  have tq : CountDvd Q e o t q := ⟨s,hs,ts⟩
  have sq : CountDvd Q e o s q := ⟨t,ht,aq_comm w ts (cd_axis w hs)⟩
  have floor : ∀ p x, BPgPrime Q e o q p →
      BNpOnly Q e o (BSpRough Q e o t (BHwLoss Q e o A B h d)) p x → Within Q e o m x := by
    rintro p x ⟨hp,miss⟩ read
    have pow := rpow_one w (cd_axis w hp.1)
    have yes : BNpPower Q e o p := ⟨p,e,hp,pow,am_one_live w⟩
    have ok : BSpAvoid Q e o t p :=
      fun r hr rp rt => miss (cd_trans w
        (cd_move w rt (am_rev (bnp_power_prime w hp pow hr rp)) am_refl) tq)
    exact large p x ⟨hp,fun ps => miss (cd_trans w ps sq)⟩
      ((read.resolve_right (fun h => h.1 yes)).2.resolve_left (fun h => h.1 ok)).2
  obtain ⟨b,hb,late⟩ := bhw_unit w ht hq (aq_live w ts nt ns) tq
  refine ⟨b,hb,?_⟩
  intro n u v z hn bn unit hits ku
  obtain ⟨a,qa⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w (bpg_unit w hq)))
    (rc_null am_refl) hn
  obtain ⟨c,aa⟩ := plus a a
  obtain ⟨x,kc,_⟩ := am_total w (cd_axis w hk) c
  have ma := am_compose w (aq_comm w ((ri_double w two).mpr kk) (cd_axis w hk))
    ((ri_double w two).mpr aa) kc
  exact within_trans w (be_mono w hk (late n u a c hn bn unit qa aa) ku kc)
    (bhw_pass w data (fun _ _ => bkr_loss_count) hq hm floor hn qa hits ma)

/-- At every fixed layer the actual marked grid eventually adds at least
    any prescribed multiple of the unit total on the same exclusion. -/
theorem bkr_loss (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (ind : BUIndependent Q e o A B e) (hk : rc_count Q e o k) :
    ∃ b, rc_count Q e o b ∧ ∀ n u x y z r, rc_count Q e o n → Within Q e o b n →
      BOTotal Q e o (BODiv Q e o (BPgUnit Q e o t)) n u →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwCut Q e o A B h d i G)))) n y →
      am_mul Q e o k u z → IntrinsicSum Q x z r → Within Q e o r y := by
  obtain ⟨b,hb,large⟩ := bkr_loss_growth w hA hB mask nh two prime ht nt ind hk
  refine ⟨b,hb,?_⟩
  intro n u x y z r hn bn unit first marked ku xz
  obtain ⟨v,hits,sum⟩ := bkr_loss_split w hA hB mask nh prime path ht nt hn first marked
  exact bds_harmonic_add w (bo_inside w) (large n u v z hn bn unit hits ku) xz sum

#print axioms bkr_loss_count
#print axioms bkr_loss_growth
#print axioms bkr_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

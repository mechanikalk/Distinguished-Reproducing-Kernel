import BHwUnit
import BHwLoss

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

/-- Scale only the original prime indicator. The same comparison
    passes through every multiple and both running sums. -/
theorem bhw_pass (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (pos : ∀ p x, F p x → rc_count Q e o x)
    (ht : rc_count Q e o t) (hk : rc_count Q e o k)
    (floor : ∀ p x, BPgPrime Q e o t p → F p x → Within Q e o k x)
    (hn : rc_count Q e o n)
    (unit : BOTotal Q e o (BODiv Q e o (BPgUnit Q e o t)) n u)
    (sum : BOTotal Q e o (BODiv Q e o F) n v)
    (ku : am_mul Q e o k u z) : Within Q e o z v := by
  have one := bpg_unit w ht
  have ka := cd_axis w hk
  obtain ⟨H,out,mul⟩ := bge_mul w one (.inl hk)
  have le : ∀ p x y, rc_count Q e o p → ¬ SameRow Q p o → H p x → F p y →
      Within Q e o x y := by
    intro p x y hp np px py
    obtain ⟨a,pa⟩ := one.1 p hp np
    have ax := mul p a x hp np pa px
    rcases pa with ⟨keep,ae⟩ | ⟨_,ao⟩
    · have xk := am_congr w ax (am_one_right w ka) am_refl ae
      obtain ⟨b,hb,ky⟩ := floor p y keep py
      exact ⟨b,hb,(ag_rows w xk am_refl am_refl).mpr ky⟩
    have xo := am_congr w ax (am_zero_right w ka) am_refl ao
    exact ⟨y,pos p y py,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
  have src := bo_repeat_data w out
  have dst := bo_repeat_data w data
  obtain ⟨x,scan⟩ := bo_exists w (bo_sum_data w src) (rc_null am_refl) hn
  have kx := bsl_total w src ka (fun _ _ _ => bsl_pass w one out ka mul) unit scan
  have bound := bsz_scan_le w (bo_sum_data w src) (bo_sum_data w dst)
    (fun _ _ _ _ _ => bsz_scan_le w src dst (fun _ _ _ _ _ => bsz_scan_le w out data le))
    scan sum
  obtain ⟨a,ha,xa⟩ := bound
  exact ⟨a,ha,(ag_rows w (am_congr w ku kx am_refl am_refl) am_refl am_refl).mpr xa⟩

/-- V eventually exceeds any fixed multiple of the original prime
    multiplicity total U. The exclusion used in the proof disappears. -/
theorem bhw_growth (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (ind : BUIndependent Q e o A B e) (hk : rc_count Q e o k) :
    ∃ b, rc_count Q e o b ∧ ∀ n x y z, rc_count Q e o n → Within Q e o b n →
      BOTotal Q e o (BODiv Q e o (BPgUnit Q e o h)) n x →
      BOTotal Q e o (BODiv Q e o (BHwLoss Q e o A B h d)) n y →
      am_mul Q e o k x z → Within Q e o z y := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := bhw_data w hA hB mask nh prime
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,kk⟩ := plus k k
  have hm := count_add w hk hk kk
  obtain ⟨t,ht,nt,div,large⟩ := bhw_many w hA hB mask nh two prime ind hm
  obtain ⟨b,hb,late⟩ := bhw_unit w hh ht nt div
  refine ⟨b,hb,?_⟩
  intro n x y z hn bn ux vy kx
  obtain ⟨a,ta⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w (bpg_unit w ht)))
    (rc_null am_refl) hn
  obtain ⟨c,aa⟩ := plus a a
  obtain ⟨v,kc,_⟩ := am_total w (cd_axis w hk) c
  have ma := am_compose w (aq_comm w ((ri_double w two).mpr kk) (cd_axis w hk))
    ((ri_double w two).mpr aa) kc
  exact within_trans w (be_mono w hk (late n x a c hn bn ux ta aa) kx kc)
    (bhw_pass w data (fun _ _ => bhw_count) ht hm large hn ta vy ma)

#print axioms bhw_pass
#print axioms bhw_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

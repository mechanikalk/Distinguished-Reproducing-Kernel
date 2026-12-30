import BPfCell
import BPfCollect
import BPfHit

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

/-- The cell at a retained prime is the reading X(a) on multiples
    and the blank on every other index. -/
theorem bpf_multiples (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hn : rc_count Q e o n) (hit : BPgPrime Q e o t p)
    (line : BOScan Q e o (BPfCell Q e o t p) o n v) :
    ∃ m r, CountDivision Q e o p n m r ∧
      BOScan Q e o (fun b z => ∃ a, am_mul Q e o p b a ∧
        BODiv Q e o (BPgUnit Q e o t) a z) o m v := by
  have hp := hit.1.1
  have np := hit.1.2.1
  have data := bo_repeat_data w (bpg_unit w ht)
  have src := bb_pass_data w data hp np
  have out := bk_stride w src hp np
  obtain ⟨s,read⟩ := bo_exists w out (rc_null am_refl) hn
  refine bor_stride_read w src hp np hn (ba_fold_move w read (am_rev (bo_forward w out ?_ line read)))
  rintro a u z ha na ⟨x,y,ax,⟨c,d,pc,test,cd⟩,xy⟩ az
  have ce := (pc.resolve_right (fun no => no.1 hit)).2
  rcases test with ⟨b,hb,pb,de⟩|⟨miss,do'⟩
  · have ye := am_congr w cd am_one_left ce de
    have ux := am_congr w xy (am_one_right w (cd_axis w
      (bsz_div_scan w (bpg_pos w) ax))) am_refl ye
    exact am_trans ux (out.2.2 a a x z ha na am_refl (.inl ⟨b,hb,pb,a,pb,ax⟩) az)
  have zo := (az.resolve_left (fun found => by
    obtain ⟨b,hb,pb,_⟩ := found
    exact miss ⟨b,hb,pb⟩)).2
  exact am_trans ((am_zero w xy).mpr (.inr ((am_zero w cd).mpr (.inr do')))) (am_rev zo)

/-- Across all multiples of p, at most one new incidence is paid
    per cofactor. Repeated factors even save that unit. -/
theorem bpf_line (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hit : BPgPrime Q e o t p)
    (line : BOScan Q e o (fun b z => ∃ a, am_mul Q e o p b a ∧
      BODiv Q e o (BPgUnit Q e o t) a z) o m v)
    (small : BOScan Q e o (BODiv Q e o (BPgUnit Q e o t)) o m a)
    (ma : IntrinsicSum Q m a k) : Within Q e o v k := by
  refine bpf_allow w (bo_repeat_data w (bpg_unit w ht)) (count_one w) ?_ line small am_one_left ma
  rintro b y x j hb nb _ ⟨c,bc,cy⟩ bx ex
  have change := bpf_hit w ht hit.1 hb nb bc bx cy
  rcases cd_decide w hit.1.1 hb with div|no
  · exact ⟨e,count_one w,(ag_rows w (change.2 (.inr div)) am_refl am_refl).mp (an_swap w ex)⟩
  exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
    ((an_group w).single (change.1 hit.2 no) (an_swap w ex))⟩

#print axioms bpf_multiples
#print axioms bpf_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

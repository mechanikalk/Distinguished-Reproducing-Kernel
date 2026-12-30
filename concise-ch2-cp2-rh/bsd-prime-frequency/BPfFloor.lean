import BPfFloorTurn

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

/-- If p copies of m fit through n, p copies of each quotient fit
    through the quotient at n, with the same excluded primes. -/
theorem bpf_floor_step (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (pm : am_mul Q e o p m u) (un : Within Q e o u n)
    (left : BPfTerm Q e o t m q a) (right : BPfTerm Q e o t n q b)
    (pa : am_mul Q e o p a x) : Within Q e o x b := by
  rcases left with ⟨hit,_,ha,hr,_,d,qa,dr⟩|⟨miss,ao⟩
  · obtain ⟨_,_,div⟩ := right.resolve_right (fun no => no.1 hit)
    have hq := hit.1.1
    obtain ⟨v,_,pd⟩ := cd_mul w hp (count_mul w hq ha qa)
    exact bwn_budget_floor w hq (count_mul w hp ha pa) div (packet_commute w pa qa pd)
      (within_trans w (be_mono w hp ⟨_,hr,dr⟩ pd pm) un)
  have bo := (right.resolve_left (fun yes => miss yes.1)).2
  exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
    (am_trans ((am_zero w pa).mpr (.inr ao)) (am_rev bo))⟩

/-- Compare the prime contributions on one common rectangle. -/
theorem bpf_floor_scale (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hn : rc_count Q e o n)
    (hp : rc_count Q e o p) (pm : am_mul Q e o p m u) (un : Within Q e o u n)
    (left : BOScan Q e o (BPfTerm Q e o t m) o i a)
    (right : BOScan Q e o (BPfTerm Q e o t n) o i b)
    (pa : am_mul Q e o p a x) : Within Q e o x b := by
  have data := bpf_term_data w ht hn
  refine left (fun i a => ∀ b x, BOScan Q e o (BPfTerm Q e o t n) o i b →
    am_mul Q e o p a x → Within Q e o x b) ?_ ?_ b x right pa
  · intro i a io ao b x read mul
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_trans ((am_zero w mul).mpr (.inr ao)) (am_rev (bk_empty w io read)))⟩
  intro i q a c hi ih iq step b y read pc
  have hq := rc_succ hi iq
  obtain ⟨_,v,qv,av⟩ := step.resolve_right (fun no => no.1 (cd_zero w hq am_refl))
  obtain ⟨d,prev⟩ := bo_exists w data (rc_null am_refl) hi
  obtain ⟨z,qz⟩ := data.1 q hq (roc_live w hi iq)
  obtain ⟨x,px,_⟩ := am_total w (cd_axis w hp) a
  obtain ⟨r,pr,_⟩ := am_total w (cd_axis w hp) v
  exact bds_harmonic_add w (ih d x prev px) (bpf_floor_step w hp pm un qv qz pr)
    (ag_distrib w av px pr pc) (bk_next w data hi iq prev qz read)

/-- On the original divisor scans, p copies of the smaller sum fit
    through the larger one, even at a zero quotient. -/
theorem bpf_floor_copies (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hm : rc_count Q e o m) (hn : rc_count Q e o n)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (pm : am_mul Q e o p m u) (un : Within Q e o u n)
    (small : BOScan Q e o (BODiv Q e o (BPgUnit Q e o t)) o m a)
    (full : BOScan Q e o (BODiv Q e o (BPgUnit Q e o t)) o n s)
    (pa : am_mul Q e o p a x) : Within Q e o x s := by
  have mn := within_trans w (be_mono w hm (be_pos w hp np)
    (am_one_right w (cd_axis w hm)) (aq_comm w pm (cd_axis w hm))) un
  exact bpf_floor_scale w ht hn hp pm un (bpf_floor_extend w ht hm hn mn small)
    (bpf_turn w ht hn full) pa

/-- Read n between p times the quotient m and p times its successor.
    The comparison uses only the two given readings of the same row. -/
theorem bpf_floor (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hn : rc_count Q e o n)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (div : CountDivision Q e o p n m r)
    (small : BOScan Q e o (BODiv Q e o (BPgUnit Q e o t)) o m a)
    (full : BOScan Q e o (BODiv Q e o (BPgUnit Q e o t)) o n s)
    (na : am_mul Q e o n a x) (mj : IntrinsicSum Q m e j)
    (js : am_mul Q e o j s y) : Within Q e o x y := by
  obtain ⟨hm,hr,⟨d,hd,_,rd⟩,u,pm,ur⟩ := div
  have hj := rc_succ hm mj
  have ha := bsz_div_scan w (fun _ _ _ _ read => bsz_div_scan w (bpg_pos w) read) small
  obtain ⟨v,hv,pj⟩ := cd_mul w hp hj
  obtain ⟨l,_,pa⟩ := cd_mul w hp ha
  obtain ⟨z,_,va⟩ := cd_mul w hv ha
  have nv := bds_harmonic_add w (bo_inside w) ⟨d,hd,rd⟩ ur
    (ag_distrib w mj pm (am_one_right w (cd_axis w hp)) pj)
  have ls := bpf_floor_copies w ht hm hn hp np pm ⟨r,hr,ur⟩ small full pa
  exact within_trans w (be_mono w ha nv (aq_comm w na (cd_axis w ha))
    (aq_comm w va (cd_axis w ha)))
    (be_mono w hj ls (bhc_assoc w (aq_comm w pj (cd_axis w hj)) pa va) js)

#print axioms bpf_floor_step
#print axioms bpf_floor_scale
#print axioms bpf_floor_copies
#print axioms bpf_floor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

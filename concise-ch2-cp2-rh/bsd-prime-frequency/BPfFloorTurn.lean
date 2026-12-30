import BEnReturn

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


/-- A retained prime contributes the number of its positive multiples
    up to the specified endpoint. All other rows are blank. -/
def BPfTerm (Q : X → X → Prop) (e o t n q y : X) : Prop :=
  (BPgPrime Q e o t q ∧ ∃ r, CountDivision Q e o q n y r) ∨
    (¬ BPgPrime Q e o t q ∧ SameRow Q y o)

theorem bpf_term_pos (_w : rw_marked Q e o f M D P)
    (hit : BPfTerm Q e o t n q y) : rc_count Q e o y := by
  rcases hit with ⟨_,_,div⟩|⟨_,yo⟩
  · exact div.1
  exact rc_null yo

theorem bpf_term_data (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hn : rc_count Q e o n) :
    BOData Q e o (BPfTerm Q e o t n) := by
  have test := bpg_test w ht
  refine ⟨?_,fun _ _ _ _ hit => .inl (bpf_term_pos w hit),?_⟩
  · intro q hq nq
    rcases test.1 q hq nq with hit|miss
    · obtain ⟨a,r,div⟩ := residue_exists w hn hq nq
      exact ⟨a,.inl ⟨hit,r,div⟩⟩
    exact ⟨o,.inr ⟨miss,am_refl⟩⟩
  intro q p a b hq nq qp left right
  have same := test.2 q p hq nq qp
  rcases left with ⟨hit,_,div⟩|⟨miss,ao⟩
  · obtain ⟨_,_,other⟩ := right.resolve_right (fun no => no.1 (same.mp hit))
    exact (residue_unique w hq div (bx_division_move w other (am_rev qp))).1
  have bo := (right.resolve_left (fun yes => miss (same.mpr yes.1))).2
  exact am_trans ao (am_rev bo)

/-- The weighted unit stride is the quotient on a retained column.
    The same computation works for a spacing beyond the endpoint. -/
theorem bpf_floor_row (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hn : rc_count Q e o n)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (line : BOScan Q e o (BLTerm Q e o (BAOnes Q e) (BPgUnit Q e o t) q) o n y) :
    BPfTerm Q e o t n q y := by
  rcases (bpg_test w ht).1 q hq nq with hit|miss
  · have src := bk_stride w (ba_ones w) hq nq
    obtain ⟨u,scan⟩ := bo_exists w src (rc_null am_refl) hn
    have yu : SameRow Q y u := by
      refine bo_forward w src ?_ line scan
      rintro i x z hi ni ⟨a,b,qa,ib,ab⟩ iz
      have ae := (qa.resolve_right (fun no => no.1 hit)).2
      exact am_congr w ab am_one_left ae (src.2.2 i i b z hi ni am_refl ib iz)
    obtain ⟨l,r,⟨hl,hr,rq,v,ql,vr⟩,ones⟩ := bor_stride_read w (ba_ones w) hq nq hn scan
    have ly := am_rev (am_trans yu (ba_triangle_scan w ones))
    exact .inl ⟨hit,r,count_move w hl ly,hr,rq,v,am_move w ql am_refl ly am_refl,vr⟩
  refine .inr ⟨miss,bk_zero w ?_ line⟩
  rintro _ _ _ _ ⟨_,_,qa,_,ab⟩
  exact (am_zero w ab).mpr (.inl (qa.resolve_left (fun yes => miss yes.1)).2)

/-- The divisor count through m can be collected by prime in a rectangle
    of any width n at least m. This permits a common width for two sums. -/
theorem bpf_floor_extend (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hm : rc_count Q e o m) (hn : rc_count Q e o n)
    (mn : Within Q e o m n)
    (full : BOScan Q e o (BODiv Q e o (BPgUnit Q e o t)) o m s) :
    BOScan Q e o (BPfTerm Q e o t m) o n s := by
  have data := bpg_unit w ht
  have ones := ba_ones w
  have rows := fun q hq nq => bl_rows w ones data (m:=q) hq nq
  have cols := fun i hi ni => bl_cols w ones data (n:=i) hi ni
  have left := bk_scan_data (R':=BLTerm Q e o (BAOnes Q e) (BPgUnit Q e o t)) w rows cols hm
  have right := bk_scan_data
    (R':=fun i q z => BLTerm Q e o (BAOnes Q e) (BPgUnit Q e o t) q i z) w cols rows hn
  obtain ⟨u,first⟩ := bo_exists w left (rc_null am_refl) hn
  obtain ⟨v,second⟩ := bo_exists w right (rc_null am_refl) hm
  have uv := bk_swap (R':=BLTerm Q e o (BAOnes Q e) (BPgUnit Q e o t))
    w rows cols hn hm first second
  have vs : SameRow Q v s := by
    refine bo_prefix w am_refl ?_ second full am_refl
    intro i j a b hi ni im ij line read
    have out := bo_repeat_data w data
    obtain ⟨c,ic⟩ := out.1 i hi ni
    exact am_trans (ba_fold_column w data hi ni (within_trans w im mn) line ic)
      (out.2.2 i j c b hi ni ij ic read)
  have terms := bpf_term_data w ht hm
  obtain ⟨z,scan⟩ := bo_exists w terms (rc_null am_refl) hn
  refine ba_fold_move w scan (am_trans (am_rev (bo_forward w terms ?_ first scan)) (am_trans uv vs))
  intro q a b hq nq line qb
  exact terms.2.2 q q a b hq nq am_refl (bpf_floor_row w ht hm hq nq line) qb

theorem bpf_turn (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hn : rc_count Q e o n)
    (full : BOScan Q e o (BODiv Q e o (BPgUnit Q e o t)) o n s) :
    BOScan Q e o (BPfTerm Q e o t n) o n s :=
  bpf_floor_extend w ht hn hn (bo_inside w) full

#print axioms BPfTerm
#print axioms bpf_term_pos
#print axioms bpf_term_data
#print axioms bpf_floor_row
#print axioms bpf_floor_extend
#print axioms bpf_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

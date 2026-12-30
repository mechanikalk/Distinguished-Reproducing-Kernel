import BAReturn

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- The scan used in BLReturn, with its output left visible. -/
def BBFold (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (n t : X) : Prop :=
  BOScan Q e o (fun m v => BLTerm Q e o F G m n v) o n t

theorem bb_supply (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) : ∃ t, BBFold Q e o F G n t :=
  bo_exists w (bl_cols w data out hn nn) (rc_null am_refl) hn

/-- As in bl_flip, keep the actual value when the two readings exchange places. -/
theorem bb_flip (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (coeff : BOData Q e o G) (hn : rc_count Q e o n)
    (nn : ¬ SameRow Q n o) (scan : BBFold Q e o F G n t) (other : BBFold Q e o G F n v) :
    SameRow Q v t := by
  obtain ⟨rows,cols⟩ := bl_pairs w data coeff n
  have rowSum := bk_scan_data w rows cols hn
  have colSum := bk_scan_data (R':=fun d m t => BLPair Q e o F G n m d t) w cols rows hn
  obtain ⟨r,first⟩ := bo_exists w rowSum (rc_null am_refl) hn
  obtain ⟨s,second⟩ := bo_exists w colSum (rc_null am_refl) hn
  have rs := bk_swap w rows cols hn hn first second
  have original := bl_cols w data coeff hn nn
  have rt := bo_forward w original (bl_pair_row w data coeff hn nn) first scan
  have matchAt : BOAgree Q e o (fun d t =>
      BOScan Q e o (fun m z => BLPair Q e o F G n m d z) o n t)
      (fun d t => BLTerm Q e o G F d n t) := by
    intro d x y hd nd line term
    have out := (bl_pairs w coeff data n).1 d hd nd
    obtain ⟨z,trans⟩ := bo_exists w out (rc_null am_refl) hn
    have xz := bo_forward w out (fun _ _ _ hm nm => bl_pair_same w data coeff hm nm hd nd)
      line trans
    exact am_trans xz (bl_pair_row w coeff data hn nn d z y hd nd trans term)
  have sv := bo_forward w (bl_cols w coeff data hn nn) matchAt second other
  exact am_trans (am_rev sv) (am_trans (am_rev rs) rt)

/-- As in bl_total_pad, all new spacings beyond the input miss. -/
theorem bb_pad (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (coeff : BOData Q e o G) (base : BBFold Q e o F G x s)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) (xn : Within Q e o x n)
    (scan : BOScan Q e o (fun m v => BLTerm Q e o F G m x v) o n u) :
    SameRow Q u s := by
  have col := bl_cols w data coeff hx nx
  refine (scan (fun i t => BOScan Q e o (fun m v => BLTerm Q e o F G m x v) o i t ∧
    (Within Q e o x i → SameRow Q t s)) ?_ ?_).2 xn
  · intro i t io to'
    refine ⟨bo_start io to',?_⟩
    rintro ⟨d,hd,xd⟩
    exact (nx (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl io).mp xd)).1).elim
  intro i m j t hi prev im step
  have now := bo_next hi prev.1 im step
  refine ⟨now,?_⟩
  intro xm
  rcases hs_row_cases w x m with eq|ne
  · have st := bo_prefix w am_refl (fun a b c d ha na _ => col.2.2 a b c d ha na)
      base now eq
    exact am_rev st
  have hm := rc_succ hi im
  obtain ⟨_,z,⟨a,b,_,mb,ab⟩,jz⟩ := step.resolve_right (fun no => no.1 (cd_zero w hm am_refl))
  rcases mb with ⟨d,hd,md,_⟩|⟨_,bo⟩
  · exact (ne (count_bound_antisymm w xm (divisor_within w hm nx ⟨d,hd,md⟩))).elim
  have jt := (rc_add_zero w ((am_zero w ab).mpr (.inr bo))).mp jz
  exact am_trans (am_rev jt) (prev.2 (bqh_back w im xm ne))

#print axioms BBFold
#print axioms bb_supply
#print axioms bb_flip
#print axioms bb_pad
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BCuReturn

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

/-- The original weighted spacing scan. Its second argument reads the
    spacing and its first argument reads the quotient. -/
def BDsPass (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (n u : X) : Prop :=
  BOScan Q e o (fun m v => BLTerm Q e o F G m n v) o n u

theorem bds_data (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (coeff : BOData Q e o G) :
    BOData Q e o (BDsPass Q e o F G) := by
  refine ⟨fun _ hn nn => bo_exists w (bl_cols w data coeff hn nn) (rc_null am_refl) hn,
    fun _ _ hn nn => bo_signed w (bl_cols w data coeff hn nn),?_⟩
  intro n m u v hn nn nm left right
  refine bo_prefix w am_refl ?_ left right nm
  intro a b i j ha na _ ab ai bj
  have row := bl_rows w data coeff ha na
  obtain ⟨z,az⟩ := row.1 m (count_move w hn nm) (fun mo => nn (am_trans nm mo))
  exact am_trans (row.2.2 n m i z hn nn nm ai az)
    ((bl_cols w data coeff (count_move w hn nm) (fun mo => nn (am_trans nm mo))).2.2
      a b z j ha na ab az bj)

/-- Enlarging the scan rectangle beyond the input adds blank cells only. -/
theorem bds_pad (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (coeff : BOData Q e o G) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xn : Within Q e o x n)
    (read : BDsPass Q e o F G x v)
    (scan : BOScan Q e o (fun m z => BLTerm Q e o F G m x z) o n u) : SameRow Q u v := by
  have col := bl_cols w data coeff hx nx
  refine (scan (fun i t => BOScan Q e o (fun m z => BLTerm Q e o F G m x z) o i t ∧
    (Within Q e o x i → SameRow Q t v)) ?_ ?_).2 xn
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
  · exact am_rev (bo_prefix w am_refl (fun a b c d ha na _ => col.2.2 a b c d ha na)
      read now eq)
  have hm := rc_succ hi im
  obtain ⟨_,z,⟨a,b,_,mb,ab⟩,jz⟩ := step.resolve_right (fun no => no.1 (cd_zero w hm am_refl))
  rcases mb with ⟨d,hd,md,_⟩|⟨_,bo⟩
  · exact (ne (count_bound_antisymm w xm (divisor_within w hm nx ⟨d,hd,md⟩))).elim
  have jt := (rc_add_zero w ((am_zero w ab).mpr (.inr bo))).mp jz
  exact am_trans (am_rev jt) (prev.2 (bqh_back w im xm ne))

theorem bds_fold (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (coeff : BOData Q e o G) (hn : rc_count Q e o n)
    (total : BOTotal Q e o (BDsPass Q e o F G) n v) :
    BOScan Q e o (BLAt Q e o F G n) o n v := by
  have sums := bk_scan_data (R':=fun x m t => BLTerm Q e o F G m x t) w
    (fun _ => bl_cols w data coeff) (fun _ => bl_rows w data coeff) hn
  obtain ⟨u,read⟩ := bo_exists w (bl_at_data w data coeff hn) (rc_null am_refl) hn
  obtain ⟨z,mid⟩ := bo_exists w (bo_sum_data w sums) (rc_null am_refl) hn
  refine ba_fold_move w read (am_trans (bl_fold w data coeff hn read mid)
    (bk_total_prefix w (bds_data w data coeff) ?_ mid total))
  exact fun _ _ _ hx nx xn line col => bds_pad w data coeff hx nx xn col line

#print axioms BDsPass
#print axioms bds_data
#print axioms bds_pad
#print axioms bds_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

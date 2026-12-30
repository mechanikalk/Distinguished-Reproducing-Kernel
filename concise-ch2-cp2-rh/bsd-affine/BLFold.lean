import BLBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F G : X → X → Prop}
variable {e o f a m n u v : X}

theorem bl_fold_product (w : rw_marked Q e o f M D P)
    (left : BOData Q e o F) (right : BOData Q e o G) :
    BOData Q e o (fun x t => ∃ a b, F x a ∧ G x b ∧ am_mul Q e o a b t) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx nx
    obtain ⟨a,xa⟩ := left.1 x hx nx
    obtain ⟨b,xb⟩ := right.1 x hx nx
    have ra := am_star_axis w (whole_real w (left.2.1 x a hx nx xa))
    obtain ⟨t,ab,_⟩ := am_total w ra b
    exact ⟨t,a,b,xa,xb,ab⟩
  · rintro x t hx nx ⟨a,b,xa,xb,ab⟩
    exact whole_mul w (left.2.1 x a hx nx xa) (right.2.1 x b hx nx xb) ab
  rintro x y t s hx nx xy ⟨a,b,xa,xb,ab⟩ ⟨c,d,yc,yd,cd⟩
  exact am_congr w ab cd (left.2.2 x y a c hx nx xy xa yc)
    (right.2.2 x y b d hx nx xy xb yd)

theorem bl_rows (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (coeff : BOData Q e o G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    BOData Q e o (BLTerm Q e o F G m) := by
  have fixed : BOData Q e o (fun _ t => G m t) :=
    ⟨fun _ _ _ => coeff.1 m hm nm,fun _ t _ _ => coeff.2.1 m t hm nm,
      fun _ _ s t _ _ _ => coeff.2.2 m m s t hm nm am_refl⟩
  exact bl_fold_product w fixed (bk_stride w data hm nm)

theorem bl_cols (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (coeff : BOData Q e o G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    BOData Q e o (fun m v => BLTerm Q e o F G m n v) :=
  bl_fold_product w coeff (bk_column w data hn nn)

theorem bl_at_data (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (coeff : BOData Q e o G) (hn : rc_count Q e o n) :
    BOData Q e o (BLAt Q e o F G n) :=
  bl_fold_product w coeff (bk_at_data w data hn)

/-- A common scalar passes through the running sum, including the empty sum. -/
theorem bl_fold_scale (w : rw_marked Q e o f M D P)
    (out : BOData Q e o G) (ra : Aligned Q e a)
    (scale : ∀ x b c, rc_count Q e o x → ¬ SameRow Q x o →
      F x b → G x c → am_mul Q e o a b c)
    (l : BOScan Q e o F o n u) (r : BOScan Q e o G o n v) :
    am_mul Q e o a u v := by
  refine l (fun x b => ∀ c, BOScan Q e o G o x c → am_mul Q e o a b c) ?_ ?_ v r
  · intro x b xo bo c read
    exact am_move w (am_zero_right w ra) am_refl (am_rev bo) (am_rev (bk_empty w xo read))
  intro i x j t hi ih ix step s read
  have hx := rc_succ hi ix
  have nx := roc_live w hi ix
  obtain ⟨_,b,xb,jb⟩ := step.resolve_right (fun no => no.1 (cd_zero w hx am_refl))
  obtain ⟨c,xc⟩ := out.1 x hx nx
  obtain ⟨k,prev⟩ := bo_exists w out (rc_null am_refl) hi
  obtain ⟨z,az,_⟩ := am_total w ra t
  have kc := ag_distrib w jb (ih k prev) (scale x b c hx nx xb xc) az
  exact am_move w az am_refl am_refl
    ((an_group w).single kc (bk_next w out hi ix prev xc read))

/-- Each spacing carries the same weight at every endpoint. Distribute it
    through the two sums on that row, then interchange the scans. -/
theorem bl_fold (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (coeff : BOData Q e o G) (hn : rc_count Q e o n)
    (l : BOScan Q e o (BLAt Q e o F G n) o n u)
    (r : BOTotal Q e o (fun x t => BOScan Q e o (fun m v => BLTerm Q e o F G m x v) o n t) n v) :
    SameRow Q u v := by
  have rows := fun m hm nm => bl_rows w data coeff (m:=m) hm nm
  have cols := fun x hx nx => bl_cols w data coeff (n:=x) hx nx
  have sums := bk_scan_data (R':=fun m => BOScan Q e o (BLTerm Q e o F G m) o) w
    (fun m hm nm => bo_sum_data w (rows m hm nm))
    (fun _ hx _ => bk_scan_data (R':=BLTerm Q e o F G) w rows cols hx) hn
  obtain ⟨z,mid⟩ := bo_exists w sums (rc_null am_refl) hn
  have zv := bk_fold (R':=BLTerm Q e o F G) w rows cols hn hn mid r
  refine am_trans (am_rev (bo_forward w (bl_at_data w data coeff hn) ?_ mid l)) zv
  rintro m t s hm nm read ⟨a,b,ma,atN,ab⟩
  have ra := am_star_axis w (whole_real w (coeff.2.1 m a hm nm ma))
  have scale : ∀ x i j, rc_count Q e o x → ¬ SameRow Q x o →
      BKStride Q e o F m x i → BLTerm Q e o F G m x j → am_mul Q e o a i j := by
    rintro x i j hx nx xi ⟨c,d,mc,xd,cd⟩
    exact am_move w cd (coeff.2.2 m m c a hm nm am_refl mc ma)
      ((bk_stride w data hm nm).2.2 x x d i hx nx am_refl xd xi) am_refl
  have row := rows m hm nm
  have prod := bl_fold_scale (F:=BOScan Q e o (BKStride Q e o F m) o) w (bo_sum_data w row) ra
    (fun _ _ _ _ _ => bl_fold_scale w row ra scale) atN read
  exact am_congr w prod ab am_refl am_refl

#print axioms bl_fold_product
#print axioms bl_rows
#print axioms bl_cols
#print axioms bl_at_data
#print axioms bl_fold_scale
#print axioms bl_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

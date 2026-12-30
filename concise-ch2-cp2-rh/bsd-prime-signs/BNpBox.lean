import BGdReturn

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

/-- A nonnegative scan contains each of its individual readings. -/
theorem bnp_sum_hit (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (pos : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → F n x → rc_count Q e o x)
    (hn : rc_count Q e o n) (left : BOScan Q e o F o n u)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dn : Within Q e o d n)
    (fd : F d x) : Within Q e o x u := by
  obtain ⟨a,ha,ad⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨b,old⟩ := bo_exists w data (rc_null am_refl) ha
  obtain ⟨c,now⟩ := bo_exists w data (rc_null am_refl) hd
  have hb := (bsz_flat_mono w data pos ha ha (bo_inside w) old old).1
  exact within_trans w ⟨b,hb,an_swap w (bk_next w data ha ad old fd now)⟩
    (bsz_flat_mono w data pos hd hn dn now left).2

theorem bnp_box_term (w : rw_marked Q e o f M D P)
    (pos : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → F n x → rc_count Q e o x)
    (weight : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → G n x → rc_count Q e o x)
    (nn : ¬ SameRow Q n o) :
    ∀ d z, rc_count Q e o d → ¬ SameRow Q d o → BLTerm Q e o F G d n z → rc_count Q e o z := by
  rintro d z hd nd ⟨x,y,gx,hit,xy⟩
  rcases hit with ⟨m,hm,dm,fy⟩|⟨_,yo⟩
  · have nm := fun mo => nn ((am_zero w dm).mpr (.inr mo))
    exact count_mul w (weight d x hd nd gx) (pos m y hm nm fy) xy
  exact rc_null ((am_zero w xy).mpr (.inr yo))

theorem bnp_box_count (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (coeff : BOData Q e o G)
    (pos : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → F n x → rc_count Q e o x)
    (weight : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → G n x → rc_count Q e o x)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (read : BDsPass Q e o F G n s) : rc_count Q e o s :=
  (bsz_flat_mono w (bl_cols w data coeff hn nn) (bnp_box_term w pos weight nn)
    hn hn (bo_inside w) read read).1

/-- The cell for an actual factorization contributes its full product. -/
theorem bnp_box_hit (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (coeff : BOData Q e o G)
    (pos : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → F n x → rc_count Q e o x)
    (weight : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → G n x → rc_count Q e o x)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (read : BDsPass Q e o F G n s)
    (hd : rc_count Q e o d) (hm : rc_count Q e o m) (dm : am_mul Q e o d m n)
    (gx : G d x) (fy : F m y) (xy : am_mul Q e o x y z) : Within Q e o z s :=
  bnp_sum_hit w (bl_cols w data coeff hn nn) (bnp_box_term w pos weight nn) hn read hd
    (fun h => nn ((am_zero w dm).mpr (.inl h))) (divisor_within w hd nn ⟨m,hm,dm⟩)
    ⟨x,y,gx,.inl ⟨m,hm,dm,fy⟩,xy⟩

/-- Interchange the scans after padding every column through n.
    The extra cells beyond each column's own endpoint are blank. -/
theorem bnp_box_swap (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (coeff : BOData Q e o G)
    (hn : rc_count Q e o n) (scan : BOScan Q e o (BDsPass Q e o F G) o n s) :
    BOScan Q e o (fun d x => BOScan Q e o (BLTerm Q e o F G d) o n x) o n s := by
  have rows := fun d hd nd => bl_rows w data coeff (m := d) hd nd
  have cols := fun i hi ni => bl_cols w data coeff (n := i) hi ni
  have across := bk_scan_data (R' := BLTerm Q e o F G) w rows cols hn
  have down := bk_scan_data (R' := fun i d x => BLTerm Q e o F G d i x) w cols rows hn
  obtain ⟨u,first⟩ := bo_exists w across (rc_null am_refl) hn
  obtain ⟨v,last⟩ := bo_exists w down (rc_null am_refl) hn
  have uv := bk_swap (R' := BLTerm Q e o F G) w rows cols hn hn first last
  refine ba_fold_move w first (am_trans uv (am_rev (bo_prefix w am_refl ?_ scan last am_refl)))
  intro i j x y hi ni lim ij read col
  obtain ⟨z,line⟩ := down.1 i hi ni
  exact am_trans (am_rev (bds_pad w data coeff hi ni lim read line))
    (down.2.2 i j z y hi ni ij line col)

/-- A fixed spacing sees only the initial quotient segment of F.
    The full initial segment therefore pays for its weighted row. -/
theorem bnp_box_row (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (coeff : BOData Q e o G)
    (pos : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → F n x → rc_count Q e o x)
    (hn : rc_count Q e o n) (left : BOScan Q e o F o n u)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (gx : G d x)
    (hx : rc_count Q e o x) (line : BOScan Q e o (BLTerm Q e o F G d) o n y)
    (ux : am_mul Q e o u x z) : Within Q e o y z := by
  have stride := bk_stride w data hd nd
  obtain ⟨_,total⟩ := bo_exists w (bo_sum_data w stride) (rc_null am_refl) hn
  obtain ⟨_,q,r,_,_,_,_,_,_,_,_,_,⟨hq,hr,_,a,dq,ar⟩,_,_,_,_,_,first,scan,_⟩ :=
    bk_interpolate w data hd nd hn total
  have qn := within_trans w (be_mono w hq (be_pos w hd nd)
    (am_one_right w (cd_axis w hq)) (aq_comm w dq (cd_axis w hq))) ⟨r,hr,ar⟩
  have small := (bsz_flat_mono w data pos hq hn qn first left).2
  refine be_mono w hx small (bl_fold_scale w (bl_rows w data coeff hd nd)
    (cd_axis w hx) ?_ scan line) (aq_comm w ux (cd_axis w hx))
  rintro i b c hi ni ib ⟨t,v,gt,iv,tv⟩
  exact am_move w tv (coeff.2.2 d d t x hd nd am_refl gt gx)
    (stride.2.2 i i v b hi ni am_refl iv ib) am_refl

/-- The sum over pairs whose product is at most n is bounded by the
    product of the two original scans through the same endpoint. -/
theorem bnp_box (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (coeff : BOData Q e o G)
    (pos : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → F n x → rc_count Q e o x)
    (weight : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → G n x → rc_count Q e o x)
    (hn : rc_count Q e o n) (left : BOScan Q e o F o n u) (right : BOScan Q e o G o n v)
    (scan : BOScan Q e o (BDsPass Q e o F G) o n s) (uv : am_mul Q e o u v z) :
    Within Q e o s z := by
  have rows := bk_scan_data (R' := BLTerm Q e o F G) w
    (fun _ => bl_rows w data coeff) (fun _ => bl_cols w data coeff) hn
  refine right (fun i b => ∀ a c,
    BOScan Q e o (fun d x => BOScan Q e o (BLTerm Q e o F G d) o n x) o i a →
      am_mul Q e o u b c → Within Q e o a c) ?_ ?_ s z (bnp_box_swap w data coeff hn scan) uv
  · intro i b io bo a c read ub
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_trans (bk_empty w io read) (am_rev ((am_zero w ub).mpr (.inr bo))))⟩
  intro i d b v hi prev id' step a c read mul
  have hd := rc_succ hi id'
  have nd := roc_live w hi id'
  obtain ⟨_,x,gx,bx⟩ := step.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
  obtain ⟨y,line⟩ := rows.1 d hd nd
  obtain ⟨t,old⟩ := bo_exists w rows (rc_null am_refl) hi
  obtain ⟨h,ub,_⟩ := am_total w (ad_axis w uv) b
  obtain ⟨k,ux,_⟩ := am_total w (ad_axis w uv) x
  exact bds_harmonic_add w (prev t h old ub)
    (bnp_box_row w data coeff pos hn left hd nd gx (weight d x hd nd gx) line ux)
    (bk_next w rows hi id' old line read) (ag_distrib w bx ub ux mul)

#print axioms bnp_sum_hit
#print axioms bnp_box_term
#print axioms bnp_box_count
#print axioms bnp_box_hit
#print axioms bnp_box_swap
#print axioms bnp_box_row
#print axioms bnp_box
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

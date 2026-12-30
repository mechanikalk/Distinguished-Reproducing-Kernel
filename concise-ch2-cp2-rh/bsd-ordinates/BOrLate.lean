import BRmReturn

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

/-- For every sufficiently large p the first-sum bound holds on
    the whole prefix through p, with allowance p j at position j.
    The cutoff covers every initial entry as well as the tail. -/
theorem bor_first_bound (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (small : BCrSmall Q e o G)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ b, rc_count Q e o b ∧ ∀ p j a x y,
      rc_count Q e o p → Within Q e o b p → rc_count Q e o j → Within Q e o j p →
      BOScan Q e o G o j a → am_mul Q e o k a x → am_mul Q e o p j y → Box Q e o x y := by
  obtain ⟨l,hl,late⟩ := small k hk nk
  obtain ⟨h,hh,early⟩ := bds_finite w (bo_sum_data w data) hl
  obtain ⟨b,hb,kh⟩ := cd_mul w hk hh
  refine ⟨b,hb,?_⟩
  intro p j a x y hp bp hj jp first ka pj
  rcases hs_row_cases w j o with jo|nj
  · have xo := (am_zero w ka).mpr (.inr (bk_empty w jo first))
    have yo := (am_zero w pj).mpr (.inr jo)
    exact ⟨y,rc_null yo,bo_inside w,.inl (am_trans xo (am_rev yo))⟩
  obtain ⟨d,hd,jd|ld⟩ := rc_distance w hj hl
  · have py := be_mono w hp (be_pos w hj nj) (am_one_right w (cd_axis w hp)) pj
    exact be_extent w (within_trans w bp py)
      (bq_box_mul w (be_self w hk) (early j a hj nj ⟨d,hd,jd⟩ first) ka kh)
  obtain ⟨v,_,jj⟩ := cd_mul w hj hj
  exact be_extent w (be_mono w hj jp jj (aq_comm w pj (cd_axis w hj)))
    (late j a x v hj nj ⟨d,hd,ld⟩ first ka jj)

/-- Read the first sum at spacing p on the very quotient of this endpoint. -/
theorem bor_stride_read (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (hn : rc_count Q e o n)
    (read : BOScan Q e o (BKStride Q e o G p) o n a) :
    ∃ j r, CountDivision Q e o p n j r ∧ BOScan Q e o G o j a := by
  have src := bk_stride w data hp np
  obtain ⟨_,total⟩ := bo_exists w (bo_sum_data w src) (rc_null am_refl) hn
  obtain ⟨_,j,r,_,_,_,_,_,_,_,_,_,div,_,_,_,_,_,first,stride,_⟩ :=
    bk_interpolate w data hp np hn total
  exact ⟨j,r,div,ba_fold_move w first (bk_same w src stride read)⟩

/-- The same p bounds every quotient through its square. Sum the
    first-sum comparisons against the actual stride of the unit row.
    This also works at composite spacings. -/
theorem bor_late (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (small : BCrSmall Q e o G)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ b, rc_count Q e o b ∧ ∀ p z n a c x y,
      rc_count Q e o p → ¬ SameRow Q p o → Within Q e o b p → am_mul Q e o p p z →
      rc_count Q e o n → Within Q e o n z →
      BKAt Q e o G n p a → BKAt Q e o (BAOnes Q e) n p c →
      am_mul Q e o k a x → am_mul Q e o p c y → Box Q e o x y := by
  obtain ⟨b,hb,bound⟩ := bor_first_bound w data small hk nk
  refine ⟨b,hb,?_⟩
  intro p z n a c x y hp np bp pp _ nz left right ka pc
  have ones := ba_ones w
  have out := bo_sum_data w (bk_stride w ones hp np)
  refine left (fun i u => Within Q e o i z → ∀ v r s,
    BKAt Q e o (BAOnes Q e) i p v → am_mul Q e o k u r → am_mul Q e o p v s →
      Box Q e o r s) ?_ ?_ nz c x y right ka pc
  · intro i u io uo _ v r s scan ku pv
    have ro := (am_zero w ku).mpr (.inr uo)
    have so := (am_zero w pv).mpr (.inr (bk_empty w io scan))
    exact ⟨s,rc_null so,bo_inside w,.inl (am_trans ro (am_rev so))⟩
  intro i d u v hi ih id step dz t r s scan kv pt
  have hd := rc_succ hi id
  obtain ⟨_,g,dg,ug⟩ := step.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
  obtain ⟨h,dh⟩ := out.1 d hd (roc_live w hi id)
  obtain ⟨l,prev⟩ := bo_exists w out (rc_null am_refl) hi
  obtain ⟨j,_,div,first⟩ := bor_stride_read w data hp np hd dg
  obtain ⟨_,_,alt,second⟩ := bor_stride_read w ones hp np hd dh
  have hj := am_trans (ba_triangle_scan w second) (am_rev (residue_unique w hp div alt).1)
  obtain ⟨count,hr,_,m,pj,mr⟩ := div
  have jp := be_order w hp np count hp pj pp (within_trans w ⟨_,hr,mr⟩ dz)
  obtain ⟨U,ku,_⟩ := am_total w (cd_axis w hk) u
  obtain ⟨V,pl,_⟩ := am_total w (cd_axis w hp) l
  obtain ⟨R,kg,_⟩ := am_total w (cd_axis w hk) g
  obtain ⟨S,ph,_⟩ := am_total w (cd_axis w hp) h
  exact be_plus w (ih (within_trans w ⟨e,count_one w,id⟩ dz) l U V prev ku pl)
    (bound p j g R S hp bp count jp first kg (am_move w ph am_refl hj am_refl))
    (ag_distrib w ug ku kg kv) (ag_distrib w (bk_next w out hi id prev dh scan) pl ph pt)

#print axioms bor_first_bound
#print axioms bor_stride_read
#print axioms bor_late
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

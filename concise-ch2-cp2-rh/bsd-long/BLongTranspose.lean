import BLongAfter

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

/-- Vanishing entries beyond a positive cut allow the very same
    scan value to be read at the cut. -/
theorem blong_trim (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (rn : Within Q e o r n)
    (blank : ∀ i x, rc_count Q e o i → ¬ SameRow Q i o →
      ¬ Within Q e o i r → F i x → SameRow Q x o)
    (scan : BOScan Q e o F o n u) : BOScan Q e o F o r u := by
  obtain ⟨v,front⟩ := bo_exists w data (rc_null am_refl) hr
  refine ba_fold_move w front ?_
  refine (scan (fun i t => BOScan Q e o F o i t ∧
    (Within Q e o r i → SameRow Q v t)) ?_ ?_).2 rn
  · intro i t io to'
    refine ⟨bo_start io to',?_⟩
    rintro ⟨d,hd,rd⟩
    exact (nr (ro_proper w (roc_nonnegative w hr) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl io).mp rd)).1).elim
  intro i j a b hi prev ij step
  have now := bo_next hi prev.1 ij step
  refine ⟨now,?_⟩
  intro rj
  rcases hs_row_cases w r j with eq|ne
  · exact bo_prefix w am_refl (fun k l x y hk nk _ => data.2.2 k l x y hk nk)
      front now eq
  have hj := rc_succ hi ij
  obtain ⟨_,x,jx,ax⟩ := step.resolve_right (fun miss => miss.1 (cd_zero w hj am_refl))
  have xo := blank j x hj (roc_live w hi ij) (fun jr => ne (count_bound_antisymm w rj jr)) jx
  exact am_trans (prev.2 (bqh_back w ij rj ne)) ((rc_add_zero w xo).mp ax)

/-- With a spacing above r, every cofactor through r² lies in the
    blank part of the after-cut row. Both scans therefore vanish. -/
theorem blong_blank (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rr : am_mul Q e o r r n)
    (hd : rc_count Q e o d) (big : ¬ Within Q e o d r)
    (read : BKAt Q e o (BLongAfter Q e o r) n d v) : SameRow Q v o := by
  refine bk_zero w (F := fun _ x => SameRow Q x o) (fun _ _ _ _ h => h)
    (bqr_scan w ?_ read)
  intro i x _ _ in' first
  refine bk_zero w (F := fun _ y => SameRow Q y o) (fun _ _ _ _ h => h)
    (bqr_scan w ?_ first)
  rintro j y hj _ ji (⟨k,hk,dk,ky⟩|⟨_,yo⟩)
  · have kr := bqr_small w hr rr hj (within_trans w ji in') hd big hk dk
    exact (ky.resolve_right (fun miss => read_no_back w miss.1 kr)).2
  exact yo

/-- At the square, read the first r spacings directly. Exchange the
    factors on the rest. Each retained product has cofactor at most r. -/
theorem blong_transpose (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (rr : am_mul Q e o r r n) (all : BOTotal Q e o (BODiv Q e o G) n u)
    (front : BOScan Q e o (BKAt Q e o G n) o r v) :
    ∃ z, BOScan Q e o (BLAt Q e o (BLongAfter Q e o r) G n) o r z ∧
      IntrinsicSum Q v z u := by
  have hn := count_mul w hr hr rr
  have rn := count_square_bound w hr rr
  have raw := bk_at_data w data hn
  have early := bfs_keep w raw (blong_test w hr)
  have late := blong_after w hr
  have left := bds_data w data late
  have right := bds_data w late data
  obtain ⟨x,short⟩ := bo_exists w early (rc_null am_refl) hn
  obtain ⟨y,long⟩ := bo_exists w (bo_sum_data w left) (rc_null am_refl) hn
  obtain ⟨z,other⟩ := bo_exists w (bo_sum_data w right) (rc_null am_refl) hn
  obtain ⟨t,total⟩ := bo_exists w raw (rc_null am_refl) hn
  have cut := blong_trim w early hr nr rn
    (fun _ _ _ _ big hit => (hit.resolve_left (fun bad => big bad.1)).2) short
  have vx := bk_same w raw front (bqr_scan w
    (fun _ _ _ _ kr hit => (hit.resolve_right (fun bad => bad.1 kr)).2) cut)
  have yz := (bo_total_iff w left right).mpr (bds_flip w data late) n y z hn
    (aq_live w rr nr nr) long other
  refine ⟨z,blong_trim w (bl_at_data w late data hn) hr nr rn ?_
    (bds_fold w late data hn other),?_⟩
  · rintro d i hd _ big ⟨a,b,_,db,ab⟩
    exact (am_zero w ab).mpr (.inr (blong_blank w hr rr hd big db))
  refine (ag_rows w (am_rev vx) yz (am_rev (bk_transfer w data hn all total))).mp ?_
  refine bk_sum w (bl_at_data w data late hn) raw ?_ short
    (bds_fold w data late hn long) total
  rintro k a b c hk nk part ⟨x,y,kx,ky,xy⟩ kc
  rcases kx with ⟨kr,xo⟩|⟨rk,xe⟩
  · exact (rc_add_zero w ((am_zero w xy).mpr (.inl xo))).mpr
      (raw.2.2 k k a c hk nk am_refl (part.resolve_right (fun no => no.1 kr)).2 kc)
  have ao := (part.resolve_left (fun yes => read_no_back w rk yes.1)).2
  exact an_swap w ((rc_add_zero w ao).mpr
    (am_congr w xy am_one_left xe (raw.2.2 k k y c hk nk am_refl ky kc)))

#print axioms blong_trim
#print axioms blong_blank
#print axioms blong_transpose
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

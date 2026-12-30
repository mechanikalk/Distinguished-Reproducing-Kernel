import BRootReturn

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

/-- At any endpoint through r(r+1), spacing d greater than r
    gives dr at least the endpoint. No cofactor beyond r is read. -/
theorem bob_blank (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rs : IntrinsicSum Q r e s)
    (prod : am_mul Q e o r s N) (lim : Within Q e o n N)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (big : ¬ Within Q e o d r)
    (read : BKAt Q e o (BLongAfter Q e o r) n d v) : SameRow Q v o := by
  obtain ⟨k,hk,nk,rk⟩ := (bsp_compare w hd (.inl hr)).resolve_left big
  have sd := bds_harmonic_add w (bo_inside w) (be_pos w hk nk) rs rk
  obtain ⟨m,_,rm⟩ := cd_mul w hr hd
  exact blong_empty_at w hr hd nd (aq_comm w rm (cd_axis w hd))
    (within_trans w lim (be_mono w hr sd prod rm)) read

/-- At n+1=r(r+1), split the actual next total at spacing r and
    exchange the factors on the rest. The resulting scan stops at r. -/
theorem bob_transpose (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (rs : IntrinsicSum Q r e s) (prod : am_mul Q e o r s N)
    (hn : rc_count Q e o n) (succ : IntrinsicSum Q n e N)
    (all : BOTotal Q e o (BODiv Q e o G) n u)
    (front : BOScan Q e o (BKAt Q e o G n) o r v) :
    ∃ z, BOScan Q e o (BLAt Q e o (BLongAfter Q e o r) G n) o r z ∧
      IntrinsicSum Q v z u := by
  have hs := rc_succ hr rs
  have rn := be_skip w rs succ (be_mono w hs (be_pos w hr nr)
    (am_one_right w (cd_axis w hs)) (aq_comm w prod (cd_axis w hs)))
  have nn : ¬ SameRow Q n o := by
    intro no
    obtain ⟨d,hd,rd⟩ := rn
    exact nr (ro_proper w (roc_nonnegative w hr) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl no).mp rd)).1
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
  have yz := (bo_total_iff w left right).mpr (bds_flip w data late) n y z hn nn long other
  refine ⟨z,blong_trim w (bl_at_data w late data hn) hr nr rn ?_
    (bds_fold w late data hn other),?_⟩
  · rintro d i hd nd big ⟨a,b,_,db,ab⟩
    exact (am_zero w ab).mpr (.inr (bob_blank w hr rs prod ⟨e,count_one w,succ⟩ hd nd big db))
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

#print axioms bob_blank
#print axioms bob_transpose
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

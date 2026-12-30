import BGrBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F : X → X → Prop}
variable {e o f a b c d k t u v x y : X}

/-- Between two scan endpoints, an upper or lower bound on each
    scaled entry costs at most one copy of c for each added index. -/
theorem bgr_window (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (rk : Aligned Q e k) (hc : rc_count Q e o c)
    (ha : rc_count Q e o a) (hd : rc_count Q e o d) (ad : IntrinsicSum Q a d b)
    (l : BOScan Q e o F o a u) (r : BOScan Q e o F o b v)
    (ku : am_mul Q e o k u x) (kv : am_mul Q e o k v y) (cd : am_mul Q e o c d t) :
    ((∀ i f z, rc_count Q e o i → Smaller Q e o a i → Within Q e o i b →
      F i f → am_mul Q e o k f z → Within Q e o z c) →
      ∀ s, IntrinsicSum Q x t s → Within Q e o y s) ∧
    ((∀ i f z, rc_count Q e o i → Smaller Q e o a i → Within Q e o i b →
      F i f → am_mul Q e o k f z → ∀ z₁, IntrinsicSum Q z c z₁ → Within Q e o o z₁) →
      ∀ s, IntrinsicSum Q y t s → Within Q e o x s) := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  refine rc_induct hd (fun j => ∀ b v y t, IntrinsicSum Q a j b → BOScan Q e o F o b v →
    am_mul Q e o k v y → am_mul Q e o c j t →
    ((∀ i f z, rc_count Q e o i → Smaller Q e o a i → Within Q e o i b →
      F i f → am_mul Q e o k f z → Within Q e o z c) →
      ∀ s, IntrinsicSum Q x t s → Within Q e o y s) ∧
    ((∀ i f z, rc_count Q e o i → Smaller Q e o a i → Within Q e o i b →
      F i f → am_mul Q e o k f z → ∀ z₁, IntrinsicSum Q z c z₁ → Within Q e o o z₁) →
      ∀ s, IntrinsicSum Q y t s → Within Q e o x s)) ?_ ?_ b v y t ad r kv cd
  · intro j jo b v y t aj scan mv cj
    have uv := bo_prefix w am_refl (fun i h g z hi ni _ => data.2.2 i h g z hi ni)
      l scan ((rc_add_zero w jo).mp aj)
    have xy := am_congr w ku mv am_refl uv
    have blank := (am_zero w cj).mpr (.inr jo)
    exact ⟨fun _ _ xs => ⟨t,rc_null blank,(ag_rows w xy am_refl am_refl).mp xs⟩,
      fun _ _ ys => ⟨t,rc_null blank,(ag_rows w xy am_refl am_refl).mpr ys⟩⟩
  intro j g hj ih jg b v y t ag scan mv cg
  obtain ⟨m,aj⟩ := plus a j
  have hm := count_add w ha hj aj
  have mb := defect_assoc w aj jg ag
  have hb := rc_succ hm mb
  have ab : Smaller Q e o a b := ⟨g,rc_succ hj jg,roc_live w hj jg,ag⟩
  have lift : ∀ i, Within Q e o i m → Within Q e o i b :=
    fun _ im => within_trans w im ⟨e,count_one w,mb⟩
  obtain ⟨q,prev⟩ := bo_exists w data (rc_null am_refl) hm
  obtain ⟨h,hit⟩ := data.1 b hb (roc_live w hm mb)
  obtain ⟨p,kq,_⟩ := am_total w rk q
  obtain ⟨z,kh,_⟩ := am_total w rk h
  obtain ⟨n,_,cj⟩ := cd_mul w hc hj
  have pz := ag_distrib w (bk_next w data hm mb prev hit scan) kq kh mv
  have nc := ag_distrib w jg cj (am_one_right w (cd_axis w hc)) cg
  have old := ih m q p n aj prev kq cj
  constructor
  · intro upper s xt
    obtain ⟨r',xn⟩ := plus x n
    have pr := old.1 (fun i f z hi ai im => upper i f z hi ai (lift i im)) r' xn
    exact bds_harmonic_add w pr (upper b h z hb ab (bo_inside w) hit kh)
      pz (defect_assoc w xn nc xt)
  intro lower s yt
  obtain ⟨r',pn⟩ := plus p n
  obtain ⟨z₁,zc⟩ := plus z c
  have xr := old.2 (fun i f z hi ai im => lower i f z hi ai (lift i im)) r' pn
  exact bds_harmonic_add w xr (lower b h z hb ab (bo_inside w) hit kh z₁ zc)
    (grp.reversible.toProbeSum.zero (ra_origin w) x).2 (bp_grid w pz nc yt pn zc)

#print axioms bgr_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

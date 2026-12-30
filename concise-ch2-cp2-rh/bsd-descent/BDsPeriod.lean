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
variable {e o f i m n t x y z : X}

/-- Adding t leaves every prime test in the cut unchanged. -/
theorem bds_shift (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (base : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t x)
    (old : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o n y)
    (tn : IntrinsicSum Q t n m)
    (full : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o m z) :
    IntrinsicSum Q x y z := by
  let F := BSpRough Q e o t (BAOnes Q e)
  have data := bsp_rough_data w (ba_ones w) ht nt
  refine old (fun a b => ∀ c d, IntrinsicSum Q t a c → BOScan Q e o F o c d →
    IntrinsicSum Q x b d) ?_ ?_ m z tn full
  · intro a b ao bo c d ta scan
    exact (rc_add_zero w bo).mpr (bo_prefix w am_refl
      (fun i j u v hi ni _ => data.2.2 i j u v hi ni) base scan ((rc_add_zero w ao).mp ta))
  intro a b u v ha ih ab step c d tb scan
  have hb := rc_succ ha ab
  obtain ⟨_,s,bs,us⟩ := step.resolve_right (fun no => no.1 (cd_zero w hb am_refl))
  have cs : F c s := by
    rcases bs with ⟨no,so⟩|⟨yes,se⟩
    · exact .inl ⟨fun keep => no (fun p hp pb pt => keep p hp (cd_add w pt pb tb) pt),so⟩
    exact .inr ⟨fun p hp pc pt => yes p hp (cd_diff w hp.1 hb pt pc tb) pt,se⟩
  obtain ⟨j,ta⟩ := (an_group w).reversible.toProbeSum.total t a
  have hj := count_add w ht ha ta
  obtain ⟨r,prev⟩ := bo_exists w data (rc_null am_refl) hj
  exact az_rotate w (ih j r ta prev) us
    (bk_next w data hj (defect_assoc w ta ab tb) prev cs scan)

theorem bds_period (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hi : rc_count Q e o i) (it : am_mul Q e o i t n)
    (base : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t x)
    (all : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o n y) :
    am_mul Q e o i x y := by
  refine rc_induct hi (fun j => ∀ m v, am_mul Q e o j t m →
    BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o m v → am_mul Q e o j x v)
    ?_ ?_ n y it all
  · intro j jo m v jt scan
    obtain ⟨_,jx,_⟩ := am_total w (ad_axis w jt) x
    have vo := bk_empty w ((am_zero w jt).mpr (.inl jo)) scan
    exact am_move w jx am_refl am_refl (am_trans ((am_zero w jx).mpr (.inl jo)) (am_rev vo))
  intro j k hj ih jk m v kt scan
  obtain ⟨d,hd,jt⟩ := cd_mul w hj ht
  obtain ⟨u,prev⟩ := bo_exists w (bsp_rough_data w (ba_ones w) ht nt) (rc_null am_refl) hd
  have td := an_swap w (ad_right w (an_group w) jk jt am_one_left kt)
  have ux := an_swap w (bds_shift w ht nt base prev td scan)
  obtain ⟨_,kx,_⟩ := am_total w (ad_axis w kt) x
  exact am_move w kx am_refl am_refl ((an_group w).single
    (ad_right w (an_group w) jk (ih d u jt prev) am_one_left kx) ux)

theorem bds_mono (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hn : rc_count Q e o n) (hm : rc_count Q e o m) (nm : Within Q e o n m)
    (l : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o n x)
    (r : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o m y) :
    rc_count Q e o x ∧ Within Q e o x y := by
  let F := BSpRough Q e o t (BAOnes Q e)
  have data := bsp_rough_data w (ba_ones w) ht nt
  have term {a b : X} (hit : F a b) : rc_count Q e o b :=
    Or.elim hit (fun no => rc_null no.2) (fun yes => count_move w (count_one w) (am_rev yes.2))
  constructor
  · refine l (fun _ u => rc_count Q e o u) (fun _ _ _ uo => rc_null uo) ?_
    rintro a b u v _ hu _ (⟨_,s,hit,us⟩|⟨_,uv⟩)
    · exact count_add w hu (term hit) us
    exact count_move w hu uv
  refine rc_induct hm (fun b => ∀ v, Within Q e o n b → BOScan Q e o F o b v →
    Within Q e o x v) ?_ ?_ y nm r
  · rintro b bo v ⟨d,hd,nd⟩ scan
    have no := (ro_proper w (roc_nonnegative w hn) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl bo).mp nd)).1
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_trans (bk_empty w no l) (am_rev (bk_empty w bo scan)))⟩
  intro a b ha ih ab v nb scan
  rcases hs_row_cases w n b with eq|ne
  · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (bo_prefix w am_refl
      (fun i j u v hi ni _ => data.2.2 i j u v hi ni) l scan eq)⟩
  obtain ⟨u,prev⟩ := bo_exists w data (rc_null am_refl) ha
  obtain ⟨s,hit⟩ := data.1 b (rc_succ ha ab) (roc_live w ha ab)
  exact within_trans w (ih u (bqh_back w ab nb ne) prev)
    ⟨s,term hit,bk_next w data ha ab prev hit scan⟩

#print axioms bds_shift
#print axioms bds_period
#print axioms bds_mono
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BZbStep
import BZbMove

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z A B : X}
variable {F G H : X → X → Prop} {C : X → Prop}

/-- The initial filter survives any common number of passes and the
    same restriction on both outputs. Use the actual cut reading. -/
theorem bzb_walk_start (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (hp : CountPrime Q e o p)
    (ok : BFsTest Q e o C) (stable : BFsStable Q e o p C)
    (rel : BEFilter Q e o p a F (BSpCut Q e o p F))
    (hc : rc_count Q e o c) (box : Box Q e o a c) (ce : IntrinsicSum Q c e v)
    (hu : rc_count Q e o u) (uv : am_mul Q e o u v x) (save : Within Q e o x p)
    (left : BORepeat Q e o F i G) (right : BORepeat Q e o (BSpCut Q e o p F) i H) :
    BZbStep Q e o u (BFsKeep Q o C G) (BFsKeep Q o C H) := by
  have cut := bsp_cut_data w src hp
  have ha := be_integer w box
  obtain ⟨I,other,filter⟩ := be_walk w src cut hp.1 hp.2.1 ha rel left
  have same := (bo_layers w cut cut other right am_refl).mpr
    (fun n _ _ hn nn => cut.2.2 n n _ _ hn nn am_refl)
  have agree : BOAgree Q e o (BFsKeep Q o C I) (BFsKeep Q o C H) := by
    rintro n y z hn nn (⟨yes,iy⟩|⟨no,yo⟩) hz
    · exact same n y z hn nn iy (hz.resolve_right (fun bad => bad.1 yes)).2
    exact am_trans yo (am_rev (hz.resolve_left (fun bad => no bad.1)).2)
  have data := bfs_keep w (bo_layer w src left).2 ok
  have mid := bfs_keep w (bo_layer w cut other).2 ok
  have out := bfs_keep w (bo_layer w cut right).2 ok
  intro k r s d j b hk hr hd rs dj su band
  exact bzb_filter w data mid hp ha (bfs_filter w hp ha ok stable filter) hc box ce hu uv save
    k r s d j b hk hr hd rs dj su (bzb_move w mid out agree band)

/-- Restore one retained column through the i passes. Each pass adds
    one unit to both radii, then the initial filter adds the last unit.
    Neither the support test nor the endpoint cutoff changes. -/
theorem bzb_walk (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (ok : BFsTest Q e o C) (stable : BFsStable Q e o p C)
    (pa : BUCoeff Q e o A B h p a)
    (hc : rc_count Q e o c) (box : Box Q e o a c) (ce : IntrinsicSum Q c e v)
    (hu : rc_count Q e o u) (up : Within Q e o u p)
    (uv : am_mul Q e o u v x) (save : Within Q e o x p)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r) (hd : rc_count Q e o d)
    (ri : IntrinsicSum Q r i t) (dj : IntrinsicSum Q d i j)
    (se : IntrinsicSum Q t e s) (lt : IntrinsicSum Q j e l) (su : Within Q e o s u)
    (band : BZbBand Q e o k r d b (BFsKeep Q o C (BSpCut Q e o p G))) :
    BZbBand Q e o k s l b (BFsKeep Q o C G) := by
  have src := (bu_reading w hA hB mask).1
  have hh := ((bu_mask w hA hB).2 h mask).1
  have rel := (bfs_column w hA hB hh hp keep pa).2
  let result := fun (m : X) (U : X → X → Prop) =>
    rc_count Q e o m ∧ BOData Q e o U ∧
    ∀ n V W, BORepeat Q e o U n V → BORepeat Q e o (BSpCut Q e o p U) n W →
      ∀ q y, rc_count Q e o q → rc_count Q e o y →
        IntrinsicSum Q q m t → IntrinsicSum Q y m j →
        BZbBand Q e o k q y b (BFsKeep Q o C W) → BZbBand Q e o k s l b (BFsKeep Q o C V)
  have restore : result i G := by
    refine path result ?_ ?_
    · intro m mo
      refine ⟨rc_null mo,src,?_⟩
      intro n V W left right q y hq hy qm ym bound
      have qs := (ag_rows w ((rc_add_zero w mo).mp qm) am_refl am_refl).mpr se
      have yl := (ag_rows w ((rc_add_zero w mo).mp ym) am_refl am_refl).mpr lt
      exact bzb_walk_start w src hp ok stable rel hc box ce hu uv save left right
        k q s y l b hk hq hy qs yl su bound
    rintro m z U ⟨hm,data,ih⟩ mz
    have div := bo_repeat_data w data
    have cut := bsp_cut_data w div hp
    have out := bo_repeat_data w (bsp_cut_data w data hp)
    refine ⟨rc_succ hm mz,div,?_⟩
    intro n V W left right q y hq hy qz yz bound
    obtain ⟨I,back,diff⟩ := bge_walk w out cut hp (bsp_cut_div w data hp) right
    have first := bfs_keep w (bo_layer w out back).2 ok
    have last := bfs_keep w (bo_layer w cut right).2 ok
    have step := bzb_diff w first last hp (bfs_diff w hp ok stable diff) hu up
    have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨a₁,qa⟩ := plus q e
    obtain ⟨a₂,ya⟩ := plus y e
    have am := bp_sum w qa qz (an_swap w mz)
    have aj := bp_sum w ya yz (an_swap w mz)
    have au : Within Q e o a₁ u := within_trans w ⟨m,hm,am⟩
      (within_trans w ⟨e,count_one w,se⟩ su)
    obtain ⟨g,en⟩ := plus e n
    have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    exact ih g V I (bsp_join w (bo_more (bo_begin am_refl) oe) left en)
      (bsp_join w (bo_more (bo_begin am_refl) oe) back en)
      a₁ a₂ (rc_succ hq qa) (rc_succ hy ya) am aj
      (step k q a₁ y a₂ b hk hq hy qa ya au bound)
  exact restore.2.2 o G _ (bo_begin am_refl) (bo_begin am_refl) r d hr hd ri dj band

#print axioms bzb_walk_start
#print axioms bzb_walk
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

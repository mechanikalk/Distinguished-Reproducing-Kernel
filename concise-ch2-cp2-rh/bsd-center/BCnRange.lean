import BCnGap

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

/-- Bound a scan increment by the number of terms times an upper
    bound on each entry, and also by the corresponding lower product. -/
theorem bcn_range (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (ab : IntrinsicSum Q a b n) (left : BOScan Q e o F o a x)
    (right : BOScan Q e o F o n y) (hl : rc_count Q e o l) (ht : rc_count Q e o t)
    (bl : am_mul Q e o b l u) (bt : am_mul Q e o b t v)
    (terms : ∀ i z, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o a i →
      Within Q e o i n → F i z → Within Q e o l z ∧ Within Q e o z t) :
    ∃ z, rc_count Q e o z ∧ IntrinsicSum Q x z y ∧ Within Q e o u z ∧ Within Q e o z v := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  refine rc_induct hb (fun j => ∀ m p q r, IntrinsicSum Q a j m → Within Q e o m n →
    BOScan Q e o F o m p → am_mul Q e o j l q → am_mul Q e o j t r →
    ∃ z, rc_count Q e o z ∧ IntrinsicSum Q x z p ∧ Within Q e o q z ∧ Within Q e o z r)
    ?_ ?_ n y u v ab (bo_inside w) right bl bt
  · intro j jo m p q r aj _ scan jl jt
    have xp := bo_prefix w am_refl (fun i h g z hi ni _ => data.2.2 i h g z hi ni)
      left scan ((rc_add_zero w jo).mp aj)
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xp,
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ((am_zero w jl).mpr (.inl jo))⟩,
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ((am_zero w jt).mpr (.inl jo)))⟩⟩
  intro j k hj ih jk m p q r ak mn scan kl kt
  obtain ⟨i,aj⟩ := plus a j
  have hi := count_add w ha hj aj
  have im := defect_assoc w aj jk ak
  have hm := rc_succ hi im
  have nm := roc_live w hi im
  obtain ⟨s,prev⟩ := bo_exists w data (rc_null am_refl) hi
  obtain ⟨f,hit⟩ := data.1 m hm nm
  obtain ⟨l₁,_,jl⟩ := cd_mul w hj hl
  obtain ⟨t₁,_,jt⟩ := cd_mul w hj ht
  obtain ⟨z,hz,xz,lz,zt⟩ := ih i s l₁ t₁ aj
    (within_trans w ⟨e,count_one w,im⟩ mn) prev jl jt
  obtain ⟨lf,ft⟩ := terms m f hm nm ⟨k,rc_succ hj jk,ak⟩ mn hit
  obtain ⟨d,hd,ld⟩ := id lf
  obtain ⟨g,zf⟩ := plus z f
  exact ⟨g,count_add w hz (count_add w hl hd ld) zf,
    az_rotate w xz zf (bk_next w data hi im prev hit scan),
    bds_harmonic_add w lz lf (ad_right w grp jk jl am_one_left kl) zf,
    bds_harmonic_add w zt ft zf (ad_right w grp jk jt am_one_left kt)⟩

theorem bcn_tri_range (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b) (ab : IntrinsicSum Q a b n)
    (l : BCnT Q e o a u) (r : BCnT Q e o n v) (bn : am_mul Q e o b n y) :
    ∃ z, rc_count Q e o z ∧ IntrinsicSum Q u z v ∧ Within Q e o z y := by
  have hn := count_add w ha hb ab
  obtain ⟨z,hz,uz,_,zy⟩ := bcn_range w (bo_sum_data w (ba_ones w)) ha hb ab l r
    (rc_null am_refl) hn (am_zero_right w (cd_axis w hb)) bn (fun i f hi _ _ it hit => by
      have fi := ba_triangle_scan w hit
      obtain ⟨d,hd,id⟩ := it
      exact ⟨⟨i,hi,(ag_rows w am_refl am_refl fi).mpr
        ((an_group w).reversible.toProbeSum.zero (ra_origin w) i).1⟩,
        ⟨d,hd,(ag_rows w fi am_refl am_refl).mpr id⟩⟩)
  exact ⟨z,hz,uz,zy⟩

theorem bcn_tri (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (tri : BCnT Q e o n t) (nn : am_mul Q e o n n s) :
    rc_count Q e o t ∧ Within Q e o t s := by
  obtain ⟨z,hz,oz,d,hd,zd⟩ := bcn_tri_range w (rc_null am_refl) hn
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) n).1
    (bo_start am_refl am_refl) tri nn
  have zt := (rc_add_zero w am_refl).mp (an_swap w oz)
  exact ⟨count_move w hz zt,d,hd,(ag_rows w zt am_refl am_refl).mp zd⟩

#print axioms bcn_range
#print axioms bcn_tri_range
#print axioms bcn_tri
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

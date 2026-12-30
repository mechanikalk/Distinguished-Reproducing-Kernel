import BSrReturn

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
variable {E₀ : X → Prop}

/-- The last floor(n/4) positions account for at least an eighth
    of the scan. At each of them, 2d ≤ n+r forces n ≤ 2r. -/
theorem bpz_quarter (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e u) (four : IntrinsicSum Q u u v)
    (eight : IntrinsicSum Q v v p) (hn : rc_count Q e o n) (vn : Within Q e o v n) :
    ∃ a b z, rc_count Q e o a ∧ rc_count Q e o b ∧ ¬ SameRow Q b o ∧
      IntrinsicSum Q a b n ∧ am_mul Q e o p b z ∧ Within Q e o n z ∧
      ∀ d r x y q, rc_count Q e o d → Smaller Q e o a d → rc_count Q e o r →
        IntrinsicSum Q d d x → IntrinsicSum Q n r y → Within Q e o x y →
        IntrinsicSum Q r r q → Within Q e o n q := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have he := count_one w
  have hu := rc_succ he two
  have hv := count_add w hu hu four
  have nv : ¬ SameRow Q v o := fun vo => ri_two_live w two
    (ro_proper w (roc_nonnegative w hu) (roc_nonnegative w hu)
      ((ag_rows w am_refl am_refl vo).mp four)).1
  obtain ⟨b,t,div⟩ := residue_exists w hn hv nv
  have eb := bwn_budget_floor w hv he div (am_one_right w (cd_axis w hv)) vn
  obtain ⟨hb,ht,⟨_,hj,_,tj⟩,l,vb,lt⟩ := div
  have nb : ¬ SameRow Q b o := by
    obtain ⟨_,hi,ei⟩ := eb
    exact fun bo => am_one_live w (ro_proper w (roc_nonnegative w he)
      (roc_nonnegative w hi) ((ag_rows w am_refl am_refl bo).mp ei)).1
  have ln : Within Q e o l n := ⟨t,ht,lt⟩
  have bn := within_trans w (be_mono w hb (be_pos w hv nv)
    (am_one_right w (cd_axis w hb)) (aq_comm w vb (cd_axis w hb))) ln
  obtain ⟨a,ha,ba⟩ := bn
  obtain ⟨z,_,pb⟩ := cd_mul w (count_add w hv hv eight) hb
  have vl := be_mono w hv eb (am_one_right w (cd_axis w hv)) vb
  have tl := within_trans w ⟨_,hj,tj⟩ vl
  have nz := bds_harmonic_add w (bo_inside w) tl lt (ad_right w grp eight vb vb pb)
  refine ⟨a,b,z,ha,hb,nb,an_swap w ba,pb,nz,?_⟩
  intro d r x y q _ ad _ dd nr xy rr
  obtain ⟨_,hi,_,ai⟩ := ad
  have le : Within Q e o a d := ⟨_,hi,ai⟩
  obtain ⟨c,_,ub⟩ := cd_mul w hu hb
  have bb := ad_right w grp two am_one_left am_one_left ub
  have cc := ad_right w grp four ub ub vb
  obtain ⟨i,aa⟩ := plus a a
  obtain ⟨j,nn⟩ := plus n n
  obtain ⟨k,rc⟩ := plus r c
  obtain ⟨g,yc⟩ := plus y c
  have ic := bp_grid w (an_swap w ba) (an_swap w ba) nn aa bb
  have iy := within_trans w (bds_harmonic_add w le le aa dd) xy
  have nk := bpg_cancel w nn (az_rotate w nr rc yc)
    (bds_harmonic_add w iy (bo_inside w) ic yc)
  have cr := be_skip w cc rc (within_trans w ln nk)
  exact within_trans w nk (bds_harmonic_add w (bo_inside w) cr rc rr)

#print axioms bpz_quarter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

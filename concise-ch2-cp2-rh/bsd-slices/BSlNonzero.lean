import BDsReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F G : X → X → Prop}
variable {e o f A B h i p d c v : X}

/-- At each pass the new reading at p is the increment at p². If the
    final prime reading is nonpositive, every increment was nonpositive. -/
theorem bsl_square_le (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (walk : BORepeat Q e o F i G)
    (hp : CountPrime Q e o p) (pp : am_mul Q e o p p d) (base : F d c) :
    ∀ x y, G p x → G d y → Within Q e o x o → Within Q e o y c := by
  have rp := cd_axis w hp.1
  have hd := count_mul w hp.1 hp.1 pp
  have nd := aq_live w pp hp.2.1 hp.2.1
  refine (walk (fun _ H => BOData Q e o H ∧ H e e ∧
    ∀ x y, H p x → H d y → Within Q e o x o → Within Q e o y c) ?_ ?_).2.2
  · intro _ _
    exact ⟨data,one,fun _ y _ dy _ =>
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (data.2.2 d d y c hd nd am_refl dy base)⟩⟩
  rintro _ _ H ⟨src,unit,ih⟩ _
  have start : BODiv Q e o H e e := bo_initial w (cd_self w (count_one w)) unit
  refine ⟨bo_repeat_data w src,start,?_⟩
  intro x y px dy neg
  obtain ⟨a,pa⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨b,db⟩ := src.1 d hd nd
  have ex := bv_power w src hp (rpow_zero rp) (am_one_right w rp) start pa px
  have xb := bv_power w src hp (rpow_one w rp) pp px db dy
  have bc := ih a b pa db (within_trans w ⟨e,count_one w,an_swap w ex⟩ neg)
  obtain ⟨g,hg,xg⟩ := neg
  exact within_trans w ⟨g,hg,bp_swap w xg
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) b).1 xb⟩ bc

/-- A retained prime above the square of the depth supplies a nonblank
    slice at the prime itself or a strictly negative one at its square. -/
theorem bsl_nonzero (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (walk : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pp : am_mul Q e o p p d) (hi2 : am_mul Q e o i i v) (lt : Smaller Q e o v p) :
    ∀ x y, G p x → G d y → ¬ SameRow Q x o ∨ Smaller Q e o y o := by
  intro x y px dy
  rcases hs_row_cases w x o with xo|nx
  · have law := bu_law w hA hB hh
    have src := bu_data w law
    have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
    have rp := cd_axis w hp.1
    obtain ⟨a,pa⟩ := src.1 p hp.1 hp.2.1
    obtain ⟨b,db⟩ := src.1 d (count_mul w hp.1 hp.1 pp) (aq_live w pp hp.2.1 hp.2.1)
    have ai := (ag_rows w am_refl am_refl xo).mp (bo_prime w src one walk hp pa px)
    obtain ⟨l,r,pe,aa,bl⟩ := be_column_pair w law hp keep pa (count_one w)
      (am_one_right w rp) pp one pa db
    have lp := am_congr w pe (am_one_right w rp) am_refl am_refl
    have rv := am_congr w (bs_neg_sq w aa ai) hi2 am_refl am_refl
    have bp := (ag_rows w am_refl lp rv).mp bl
    have yb := bsl_square_le w src one walk hp pp db x y px dy
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr xo⟩
    obtain ⟨g,hg,ng,vg⟩ := lt
    have grp := an_group w
    obtain ⟨s,bg⟩ := grp.reversible.toProbeSum.total b g
    have so := grp.cancel (az_rotate w (an_swap w bp) bg vg)
      (grp.reversible.toProbeSum.zero (ra_origin w) p).2 am_refl
    exact .inr (bh_then w yb ⟨g,hg,ng,(ag_rows w am_refl am_refl so).mp bg⟩)
  exact .inl nx

#print axioms bsl_square_le
#print axioms bsl_nonzero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

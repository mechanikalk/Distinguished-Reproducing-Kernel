import BSzDivCount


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

/-- Comparison respects the divisibility filter, including the all-index scan. -/
theorem bsz_scan_le (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (out : BOData Q e o G)
    (le : ∀ n x y, rc_count Q e o n → ¬ SameRow Q n o → F n x → G n y → Within Q e o x y)
    (l : BOScan Q e o F t n x) (r : BOScan Q e o G t n y) : Within Q e o x y := by
  refine l (fun a u => ∀ b v, SameRow Q a b → BOScan Q e o G t b v →
    Within Q e o u v) ?_ ?_ n y am_refl r
  · intro a u ao uo b v ab right
    rcases bo_cases right with ⟨_,vo⟩|⟨c,_,hc,_,cb,_⟩
    · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans uo (am_rev vo))⟩
    exact (roc_live w hc cb (am_trans (am_rev ab) ao)).elim
  intro a b u v ha ih ab step c z bc right
  rcases bo_cases right with ⟨co,_⟩|⟨d,s,_,prev,dc,test⟩
  · exact (roc_live w ha ab (am_trans bc co)).elim
  have us := ih d s (rc_injective w ab dc bc) prev
  rcases step with ⟨hit,i,bi,ui⟩|⟨miss,uv⟩
  · obtain ⟨_,j,cj,sj⟩ := test.resolve_right (fun no => no.1 (cd_move w hit bc am_refl))
    have hb := rc_succ ha ab
    have nb := roc_live w ha ab
    obtain ⟨p,bp⟩ := src.1 b hb nb
    obtain ⟨q,bq⟩ := out.1 b hb nb
    exact bds_harmonic_add w us (le b p q hb nb bp bq)
      ((ag_rows w am_refl (src.2.2 b b i p hb nb am_refl bi bp) am_refl).mp ui)
      ((ag_rows w am_refl (am_rev (out.2.2 b c q j hb nb bc bq cj)) am_refl).mp sj)
  have sz := (test.resolve_left (fun yes => miss (cd_move w yes.1 (am_rev bc) am_refl))).2
  obtain ⟨g,hg,ug⟩ := us
  exact ⟨g,hg,(ag_rows w uv am_refl sz).mp ug⟩

/-- A vanishing scan of counts forces every included value to vanish. -/
theorem bsz_scan_zero (w : rw_marked Q e o f M D P) (data : BOData Q e o W)
    (pos : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → W n x → rc_count Q e o x)
    (scan : BOScan Q e o W n a u) (uo : SameRow Q u o)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dvd : CountDvd Q e o d n)
    (da : Within Q e o d a) (dv : W d v) : SameRow Q v o := by
  refine (scan (fun b z => rc_count Q e o z ∧
    (SameRow Q z o → Within Q e o d b → SameRow Q v o)) ?_ ?_).2 uo da
  · intro b z bo zo
    refine ⟨rc_null zo,?_⟩
    rintro _ ⟨g,hg,dg⟩
    exact (nd (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl bo).mp dg)).1).elim
  rintro b c x y hb ih bc (⟨_,r,cr,xr⟩|⟨miss,xy⟩)
  · have hr := pos c r (rc_succ hb bc) (roc_live w hb bc) cr
    refine ⟨count_add w ih.1 hr xr,?_⟩
    intro yo bound
    have both := ro_proper w (roc_nonnegative w ih.1) (roc_nonnegative w hr)
      ((ag_rows w am_refl am_refl yo).mp xr)
    rcases hs_row_cases w d c with eq|ne
    · exact am_trans (data.2.2 d c v r hd nd eq dv cr) both.2
    exact ih.2 both.1 (bqh_back w bc bound ne)
  exact ⟨count_move w ih.1 xy,fun yo bound => ih.2 (am_trans xy yo)
    (bqh_back w bc bound (fun eq => miss (cd_move w dvd eq am_refl)))⟩

theorem bsz_pos (w : rw_marked Q e o f M D P) (path : BInStack Q e o (BAOnes Q e) s W) :
    ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → W n x → rc_count Q e o x := by
  refine path (fun _ H => ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → H n x →
    rc_count Q e o x) ?_ ?_
  · exact fun _ _ _ _ _ _ xe => count_move w (count_one w) (am_rev xe)
  rintro _ _ _ old _ _ _ _ _ ⟨_,_,_,scan⟩
  exact bsz_div_scan w old scan

#print axioms bsz_scan_le
#print axioms bsz_scan_zero
#print axioms bsz_pos
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

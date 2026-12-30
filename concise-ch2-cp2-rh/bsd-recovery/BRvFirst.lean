import BRvUniform
import BRvPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F G R : X → X → Prop}
variable {e o f i n r t u v : X}

/-- If a running sum is blank before i, so is the input. At the
    first positive index its previous sum is the empty scan. -/
theorem brv_unscan (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (blank : ∀ d y, rc_count Q e o d → ¬ SameRow Q d o → Smaller Q e o d i →
      BOScan Q e o F o d y → SameRow Q y o) :
    ∀ d y, rc_count Q e o d → ¬ SameRow Q d o → Smaller Q e o d i →
      F d y → SameRow Q y o := by
  intro d y hd nd di dy
  obtain ⟨a,ha,ad⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨x,ax⟩ := bo_exists w data (rc_null am_refl) ha
  obtain ⟨z,dz⟩ := bo_exists w data (rc_null am_refl) hd
  have xo : SameRow Q x o := by
    rcases hs_row_cases w a o with ao|na
    · exact bk_empty w ao ax
    exact blank a x ha na (read_smaller_back w ad di) ax
  exact am_trans ((rc_add_zero w xo).mp (an_swap w (bk_next w data ha ad ax dy dz)))
    (blank d z hd nd di dz)

/-- Between the first retained index and its double, every proper
    divisor is still in the blank prefix. The entire double total of
    the divisor pass here is the original double total. -/
theorem brv_first (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (rest : BOData Q e o R) (tail : BRvTail Q e o G r R)
    (hr : rc_count Q e o r) (ri : IntrinsicSum Q r e i) (ii : IntrinsicSum Q i i t)
    (hn : rc_count Q e o n) (rn : Smaller Q e o r n) (nt : Smaller Q e o n t)
    (full : BOTotal Q e o G n u) (late : BOTotal Q e o (BODiv Q e o R) n v) :
    SameRow Q v u := by
  have blank : ∀ d y, rc_count Q e o d → ¬ SameRow Q d o → Smaller Q e o d i →
      BOTotal Q e o R d y → SameRow Q y o := by
    rintro d y hd _ ⟨g,hg,ng,dg⟩ dy
    obtain ⟨j,hj,jg⟩ := (rc_cases hg).resolve_left ng
    obtain ⟨a,dj⟩ := (an_group w).reversible.toProbeSum.total d j
    have ar := rc_injective w (defect_assoc w dj jg dg) ri am_refl
    obtain ⟨x,dx⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hd
    exact (tail d x y hd dx dy).1 ⟨j,hj,(ag_rows w am_refl am_refl ar).mp dj⟩
  have zero := brv_unscan w rest (brv_unscan w (bo_sum_data w rest) blank)
  obtain ⟨x,nx⟩ := bo_exists w (bo_sum_data w rest) (rc_null am_refl) hn
  refine am_trans (am_rev (bk_total_prefix w (bo_repeat_data w rest) ?_ nx late))
    ((tail n u x hn full nx).2 rn)
  intro d a b hd nd dn da db
  obtain ⟨p,hp,pd⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨s,scan⟩ := bo_exists w rest hd hp
  have so := bin_early w (rc_succ hr ri) ii zero (bh_then w dn nt) pd scan
  exact (rc_add_zero w so).mp (bin_add w rest hd nd da ⟨p,hp,pd,scan⟩ db)

/-- Pick the cut immediately before the tested endpoint. The same
    uniform bound now applies directly to the original total. -/
theorem brv_uniform_thin (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (uniform : BRvUniform Q e o G) : BOThin Q e o G := by
  intro m hm nm
  obtain ⟨b,hb,all⟩ := uniform m hm nm
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨c,bc⟩ := plus b e
  refine ⟨c,rc_succ hb bc,?_⟩
  intro n u y s hn nz cn full mu sq
  obtain ⟨r,hr,rn⟩ := (rc_cases hn).resolve_left nz
  obtain ⟨R,rest,tail⟩ := brv_tail w data hr
  obtain ⟨v,late⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w rest)) (rc_null am_refl) hn
  obtain ⟨t,nn⟩ := plus n n
  have vu := brv_first w data rest tail hr rn nn hn ⟨e,count_one w,am_one_live w,rn⟩
    ⟨n,hn,nz,nn⟩ full late
  exact all r R hr (be_skip w bc rn cn) rest tail n v y s hn late
    (am_move w mu am_refl (am_rev vu) am_refl) sq

#print axioms brv_unscan
#print axioms brv_first
#print axioms brv_uniform_thin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

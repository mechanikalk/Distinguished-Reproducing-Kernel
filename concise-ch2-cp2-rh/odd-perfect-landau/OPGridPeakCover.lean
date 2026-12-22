import OPGridPeakSelect

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- An endpoint cover forces a prime past the scaled last
    input, at some positive index no greater than that endpoint. -/
theorem op_grid_peak_cover (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (dg : am_mul Q e o d g f')
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) (dr : CountDvd Q e o d r)
    (rf : am_mul Q e o r f' m)
    (cover : ∃ i b a n c y, rc_count Q e o k ∧ (¬ SameRow Q k o) ∧ am_mul Q e o d k i ∧
        OPFact Q e o i b ∧ OPSilent Q e o a ∧ CountDvd Q e o a b ∧ am_mul Q e o m k n ∧
        rc_count Q e o c ∧ (¬ SameRow Q c o) ∧ rpow_at Q e o c t y ∧ Smaller Q e o y a ∧
        ∀ x, rc_count Q e o x → (¬ SameRow Q x o) → Within Q e o x n → CountDvd Q e o x c) :
    ∃ j x a n p u v, rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ Within Q e o j k ∧
      rc_count Q e o k ∧ am_mul Q e o f' j x ∧ am_mul Q e o x x a ∧ IntrinsicSum Q a e n ∧
      CountPrime Q e o p ∧ CountDvd Q e o p n ∧ am_mul Q e o f' k u ∧
      am_mul Q e o r u v ∧ Smaller Q e o v p := by
  have hf := count_mul w (rc_succ (count_one w) two) hg dg
  have nf := aq_live w dg (roc_live w (count_one w) two) ng
  obtain ⟨i,b,h,v,c,y,hk,_,dk,fact,sh,hb,mk,hc,nc,ct,low,all⟩ := cover
  obtain ⟨j,x,a,n,p,z,s,hj,nj,jk,fj,xx,ae,hp,pz,sn,miss⟩ :=
    op_stride_peak w two hg ng dg hk dk fact sh hb (op_period_power_count w hc ct)
      (op_pow_live w nc ct) low
  have hx := count_mul w hf hj fj
  obtain ⟨u,hu,fk⟩ := cd_mul w hf hk
  have ru := op_reassociate w rf fk mk
  have hv := count_mul w hr hu ru
  obtain ⟨q,hq,rx⟩ := cd_mul w hr hx
  obtain ⟨w',_,qq⟩ := cd_mul w hq hq
  obtain ⟨b',_,vv⟩ := cd_mul w hv hv
  have qv := op_within_mul w hr (op_within_mul w hf jk fj fk) rx ru
  have nw := (op_wide_size w two hr nr dr hx (aq_live w fj nf nj) xx ae rx qq).2.2
  have ns := within_trans w nw (op_mul_limits w hv hq qv qv qq vv)
  have sb := within_trans w
    (divisor_within w (op_period_power_count w hp.1 pz) (roc_live w (count_mul w hx hx xx) ae) sn) ns
  have vp := (op_bound w hp.1 hv).resolve_left fun pv =>
    miss (op_cover_cube w two three hv vv hc ct all hp.1 hp.2.1 pv pz sb)
  have pn : CountDvd Q e o p n := by
    rcases rc_cases (rpow_count pz) with zo|⟨j',hj',je⟩
    · have se := (rpow_zero_iff w (cd_axis w hp.1) zo).mp pz
      exact (miss ⟨y,op_period_power_count w hc ct,
        am_move w am_one_left (am_rev se) am_refl am_refl⟩).elim
    obtain ⟨z',_,pj,_⟩ := rpow_total w (cd_axis w hp.1) hj'
    exact cd_trans w ⟨z',op_period_power_count w hp.1 pj,(rpow_step w pj je).mp pz⟩ sn
  exact ⟨j,x,a,n,p,u,v,hj,nj,jk,hk,fj,xx,ae,hp,pn,fk,ru,vp⟩

#print axioms op_grid_peak_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

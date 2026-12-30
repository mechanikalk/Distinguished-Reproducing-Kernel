import BCnAverage

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F G : X → X → Prop}
variable {e o f p m l n a x y : X}

/-- Multiply in the positive rows below p first. None can contribute
    a factor p. Adjoining the last row then supplies exactly one. -/
theorem bcn_residue_cover (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p) :
    ∃ m l, rc_count Q e o m ∧ ¬ CountDvd Q e o p m ∧ am_mul Q e o p m l ∧
      rc_count Q e o l ∧ ¬ SameRow Q l o ∧ BACovers Q e o p l := by
  obtain ⟨n,hn,np⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have first : ∃ m, rc_count Q e o m ∧ ¬ CountDvd Q e o p m ∧ BACovers Q e o n m := by
    refine rc_induct hn (fun i => Smaller Q e o i p →
      ∃ m, rc_count Q e o m ∧ ¬ CountDvd Q e o p m ∧ BACovers Q e o i m)
      ?_ ?_ ⟨e,count_one w,am_one_live w,np⟩
    · intro i io _
      refine ⟨e,count_one w,fun pe => bp_odd_one w hp (bhc_signed pe),?_⟩
      rintro d hd nd ⟨v,hv,dv⟩
      exact (nd (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hv)
        ((ag_rows w am_refl am_refl io).mp dv)).1).elim
    intro i j hi ih ij jp
    obtain ⟨u,hu,pu,cover⟩ := ih (read_smaller_back w ij jp)
    have hj := rc_succ hi ij
    obtain ⟨v,hv,ju⟩ := cd_mul w hj hu
    refine ⟨v,hv,fun pv => read_no_back w jp (divisor_within w hp.1 (roc_live w hi ij)
      ((count_euclid w hp hj hu ju pv).resolve_right pu)),?_⟩
    intro d hd nd dj
    rcases hs_row_cases w d j with eq|ne
    · exact ⟨u,hu,am_move w ju (am_rev eq) am_refl am_refl⟩
    exact cd_trans w (cover d hd nd (bqh_back w ij dj ne)) ⟨j,hj,aq_comm w ju (cd_axis w hu)⟩
  obtain ⟨m,hm,miss,cover⟩ := first
  obtain ⟨l,hl,pm⟩ := cd_mul w hp.1 hm
  refine ⟨m,l,hm,miss,pm,hl,aq_live w pm hp.2.1 (fun mo => miss (cd_zero w hp.1 mo)),?_⟩
  intro d hd nd dp
  rcases hs_row_cases w d p with eq|ne
  · exact ⟨m,hm,am_move w pm (am_rev eq) am_refl am_refl⟩
  exact cd_trans w (cover d hd nd (bqh_back w np dp ne)) ⟨p,hp.1,aq_comm w pm (cd_axis w hm)⟩

/-- Scanning preserves divisibility throughout the range below p. -/
theorem bcn_residue_scan (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (term : ∀ d t, rc_count Q e o d → ¬ SameRow Q d o → Smaller Q e o d p →
      F d t → BPEven Q e o p t)
    (np : Smaller Q e o n p) (read : BOScan Q e o F o n a) : BPEven Q e o p a := by
  refine read (fun i u => Smaller Q e o i p → BPEven Q e o p u)
    (fun _ _ _ uo _ => bhc_signed (cd_zero w hp.1 uo)) ?_ np
  intro i d u v hi ih id' step dp
  have hd := rc_succ hi id'
  obtain ⟨_,t,dt,ut⟩ := step.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
  exact bp_even_add w (ih (read_smaller_back w id' dp)) (term d t hd (roc_live w hi id') dp dt) ut

/-- Clearing by pm, the last entry of the double scan is mx modulo p.
    All earlier entries disappear in both scans. -/
theorem bcn_residue (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hp : CountPrime Q e o p) (hm : rc_count Q e o m) (pm : am_mul Q e o p m l)
    (gp : G p x) (mx : am_mul Q e o m x y)
    (mean : BOTotal Q e o (BSpSlice Q e o G l) p a) :
    ∃ z, BPEven Q e o p z ∧ IntrinsicSum Q z y a := by
  have term : ∀ d t, rc_count Q e o d → ¬ SameRow Q d o → Smaller Q e o d p →
      BSpSlice Q e o G l d t → BPEven Q e o p t := by
    rintro d t hd nd dp ⟨q,g,hq,dq,dg,qg⟩
    have div := (count_euclid w hp hd hq dq ⟨m,hm,pm⟩).resolve_left
      (fun pd => read_no_back w dp (divisor_within w hp.1 nd pd))
    exact bp_even_times w (bhc_signed div) (data.2.1 d g hd nd dg) qg
  obtain ⟨i,u,_,old,ip,step⟩ := (bo_cases mean).resolve_left (fun z => hp.2.1 z.1)
  obtain ⟨_,r,now,ur⟩ := step.resolve_right (fun no => no.1 (cd_zero w hp.1 am_refl))
  obtain ⟨j,v,_,prev,jp,last⟩ := (bo_cases now).resolve_left (fun z => hp.2.1 z.1)
  obtain ⟨_,s,⟨q,g,_,pq,pg,qg⟩,vs⟩ := last.resolve_right (fun no => no.1 (cd_zero w hp.1 am_refl))
  have sy := am_congr w qg mx ((am_cancel w hp.2.1 pq pm).mpr am_refl)
    (data.2.2 p p g x hp.1 hp.2.1 am_refl pg gp)
  have pu := bcn_residue_scan w hp (F:=BOScan Q e o (BSpSlice Q e o G l) o)
    (fun _ _ _ _ => bcn_residue_scan w hp term) ⟨e,count_one w,am_one_live w,ip⟩ old
  have pv := bcn_residue_scan w hp term ⟨e,count_one w,am_one_live w,jp⟩ prev
  obtain ⟨z,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  exact ⟨z,bp_even_add w pu pv uv,defect_assoc w uv ((ag_rows w am_refl sy am_refl).mp vs) ur⟩

#print axioms bcn_residue_cover
#print axioms bcn_residue_scan
#print axioms bcn_residue
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

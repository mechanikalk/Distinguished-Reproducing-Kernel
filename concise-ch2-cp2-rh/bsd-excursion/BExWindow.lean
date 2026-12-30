import BSgReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d a : X} {G : X → X → Prop}

/-- At a nonzero entry, either the preceding sum is nonzero or adding
    the entry makes the new sum nonzero. The blank endpoint cannot be
    selected, so this works also at the first positive row. -/
theorem bex_neighbor (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (da : G d a) (na : ¬ SameRow Q a o)
    (supply : ∀ i, rc_count Q e o i → Within Q e o i d → ∃ u, BOScan Q e o G o i u) :
    ∃ r v, rc_count Q e o r ∧ ¬ SameRow Q r o ∧ Within Q e o r d ∧
      (∀ i k, Within Q e o r i → IntrinsicSum Q i e k → Within Q e o d k) ∧
      BOScan Q e o G o r v ∧ ¬ SameRow Q v o := by
  obtain ⟨i,hi,id'⟩ := (rc_cases hd).resolve_left nd
  have le : Within Q e o i d := ⟨e,count_one w,id'⟩
  obtain ⟨u,old⟩ := supply i hi le
  rcases hs_row_cases w u o with uo|nu
  · have ua := an_swap w ((rc_add_zero w uo).mpr (show SameRow Q a a from am_refl))
    exact ⟨d,a,hd,nd,bo_inside w,fun _ _ dj jk => within_trans w dj ⟨e,count_one w,jk⟩,
      bo_next hi old id' (.inl ⟨cd_zero w hd am_refl,a,da,ua⟩),na⟩
  exact ⟨i,u,hi,fun io => nu (bk_empty w io old),le,
    fun _ _ ij jk => bds_harmonic_add w ij (bo_inside w) id' jk,old,nu⟩

/-- A nonzero coefficient forces a nonzero cleared mass at one of
    the last four endpoints through d. The first two scans recover
    a nonzero double total. Its clearing quotient is positive, so
    the third scan can move the witness back at most one more step. -/
theorem bex_window (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (da : G d a) (na : ¬ SameRow Q a o) :
    ∃ r l v, rc_count Q e o r ∧ Within Q e o r d ∧
      (∀ i j k, IntrinsicSum Q r e i → IntrinsicSum Q i e j →
        IntrinsicSum Q j e k → Within Q e o d k) ∧
      rc_count Q e o l ∧ ¬ SameRow Q l o ∧ BCnCovers Q e o r l ∧
      BOScan Q e o (BCnPart Q e o G l) o r v ∧ ¬ SameRow Q v o := by
  obtain ⟨n,x,hn,nn,nd',first,nx,nz⟩ := bex_neighbor w hd nd da na
    (fun _ hi _ => bo_exists w data (rc_null am_refl) hi)
  obtain ⟨m,y,hm,nm,mn,second,my,ny⟩ := bex_neighbor (G := BOScan Q e o G o) w hn nn nx nz
    (fun _ hi _ => bo_exists w (bo_sum_data w data) (rc_null am_refl) hi)
  obtain ⟨l,hl,nl,cover⟩ := bcn_mass_cover w hm
  have shorter : ∀ i, Within Q e o i m → BCnCovers Q e o i l :=
    fun _ im t b c u v ht nt ti => cover t b c u v ht nt (within_trans w ti im)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,mb⟩ := plus m e
  obtain ⟨c,bc⟩ := plus b e
  have hb := rc_succ hm mb
  obtain ⟨u,hu,mc⟩ := cd_mul w hm (rc_succ hb bc)
  obtain ⟨p,_,bu⟩ := cd_mul w hb hu
  obtain ⟨q,hq,pq⟩ := cover m b c u p hm nm (bo_inside w) mb bc mc bu
  obtain ⟨z,qy,_⟩ := am_total w (cd_axis w hq) y
  have term : BCnPart Q e o G l m z := ⟨b,c,u,p,q,y,mb,bc,mc,bu,hq,pq,my,qy⟩
  have live := aq_live w qy (fun qo => nl ((am_zero w pq).mpr (.inr qo))) ny
  obtain ⟨r,v,hr,_,rm,third,scan,nv⟩ := bex_neighbor (G := BCnPart Q e o G l) w hm nm term live
    (fun i hi im => bcn_mass_read w data hi (shorter i im))
  refine ⟨r,l,v,hr,within_trans w rm (within_trans w mn nd'),?_,hl,nl,shorter r rm,scan,nv⟩
  intro i j k ri ij jk
  exact first j k (second i j (third r i (bo_inside w) ri) ij) jk

#print axioms bex_neighbor
#print axioms bex_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

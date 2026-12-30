import BCnBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f A B h i j : X}

/-- A free adjoining gives the strict upper bound at the retained primes.
    The positive pass count makes the opposite bound strict as well.
    Hence a multiple of p in this interval must be zero. -/
theorem bcn_small (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (advance : BUAdvance Q e o A B j)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (ni : ¬ SameRow Q i o) :
    BVOutside Q e o (fun p => ∀ v, G p v → (BPEven Q e o p v ↔ SameRow Q v o)) := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := (bu_reading w hA hB mask).1
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have hi := (bo_layer w data path).1
  have upper := bk_margin w hA hB mask nh (bk_marks w advance) (count_one w) path
  refine bv_map (bv_join w (bv_keep hh nh) upper) ?_
  rintro p hp ⟨keep,margin⟩ v read
  refine ⟨?_,fun vo => ⟨o,.inl (rc_null am_refl),
    am_move w (am_zero_right w (cd_axis w hp.1)) am_refl am_refl (am_rev vo)⟩⟩
  rintro ⟨u,hu,pu⟩
  rcases hs_row_cases w v o with vo|nv
  · exact vo
  rcases hu with pos|⟨d,hd,du⟩
  · obtain ⟨b,vb⟩ := plus v e
    have pv := divisor_within w hp.1 nv ⟨u,pos,pu⟩
    exact (read_no_back w ⟨e,count_one w,am_one_live w,vb⟩
      (within_trans w (margin v b read vb) pv)).elim
  obtain ⟨a,old⟩ := data.1 p hp.1 hp.2.1
  have ai := bo_prime w data one path hp old read
  obtain ⟨t,_,pd⟩ := cd_mul w hp.1 hd
  have tv := ag_distrib w du pd pu (am_zero_right w (cd_axis w hp.1))
  have nt : ¬ SameRow Q t o := fun to' => nv ((rc_add_zero w to').mp (an_swap w tv))
  have pt := divisor_within w hp.1 nt ⟨d,hd,pd⟩
  obtain ⟨b,it⟩ := plus i t
  have ab := az_rotate w ai it (an_swap w tv)
  have bp := bk_upper w (be_neg w ab (be_column_box w hA hB hh hp keep old))
  exact (read_no_back w ⟨i,hi,ni,an_swap w it⟩ (within_trans w bp pt)).elim

#print axioms bcn_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

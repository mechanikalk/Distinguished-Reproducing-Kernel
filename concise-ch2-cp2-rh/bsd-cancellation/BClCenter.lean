import BObReturn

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

/-- The collision bound on this layer supplies the linear estimate for
    every active slice, independently of any choice of points. -/
theorem bcl_sample (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BCnSample Q e o (BUCoeff Q e o A B h) G i := by
  obtain ⟨k,hk,nk,linear⟩ := bcv_linear w hA hB mask nh path
  intro d t a p hd nd ht nt dt da na hp np ne
  obtain ⟨dst,_,transfer,_⟩ := (bsl_active w hA hB mask path hd nd da na).2.2.2.2 t ht nt dt
  have same := (transfer o i (rc_null am_refl) ((rc_add_zero w am_refl).mpr am_refl)).symm.trans
    (bo_replace w dst dst (fun n _ _ hn nn => dst.2.2 n n _ _ hn nn am_refl)
      (bo_begin am_refl) am_refl)
  exact ⟨fun fade => bgr_restrict (same.mp fade),fun mesh =>
    same.mpr (bgr_recover w dst hk nk (bcn_cut w hk linear) hp np ne mesh)⟩

/-- Outside a finite support the prime entry has magnitude at most
    the predecessor of its prime. This also holds at depth zero. -/
theorem bcl_small (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BVOutside Q e o (fun p => ∀ v, G p v → (BPEven Q e o p v ↔ SameRow Q v o)) := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  refine bv_map (bcv_powers w hA hB mask nh path) ?_
  rintro p hp ⟨_,r,_,rp,box⟩ v read
  refine ⟨?_,fun vo => ⟨o,.inl (rc_null am_refl),
    am_move w (am_zero_right w (cd_axis w hp.1)) am_refl am_refl (am_rev vo)⟩⟩
  intro ev
  rcases hs_row_cases w v o with vo|nv
  · exact vo
  obtain ⟨a,ha,ar,sign⟩ := box v read
  have pa := bmag_lower w data hp.1 hp.2.1 hp.1 read nv ev ⟨ha,v,read,sign⟩
  exact (read_no_back w ⟨e,count_one w,am_one_live w,rp⟩ (within_trans w pa ar)).elim

/-- The marked average reads the same prime branch for every list of
    this length. No free extension of the list is required. -/
theorem bcl_marks (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (list : BVList Q e o A B i H) : BVOutside Q e o (BCnMark Q e o A B h i H G) := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have marks := bsl_marks w hA hB mask nh path list
  have small := bcl_small w hA hB mask nh path
  refine bv_map (bv_join w marks small) ?_
  rintro p hp ⟨⟨keep,u,c,r,x,b,y,pp,read,px,cx,fork,branch⟩,test⟩
  refine ⟨keep,u,c,r,x,b,y,pp,read,px,cx,fork,?_,?_⟩
  · obtain ⟨m,l,hm,miss,pm,hl,nl,cover⟩ := bcn_residue_cover w hp
    obtain ⟨a,mean⟩ := bcn_average_read w data hp.1 cover
    exact ⟨m,l,a,hm,miss,pm,hl,nl,cover,mean⟩
  intro m l a hm miss pm mean
  have iff' := bcn_decide w data hp hm miss pm px cx (test x px) mean
  refine ⟨iff',?_⟩
  rcases branch with ⟨no,rest⟩|⟨cp,rest⟩
  · exact .inl ⟨fun yes => no (iff'.mp yes),rest⟩
  exact .inr ⟨iff'.mpr cp,rest⟩

#print axioms bcl_sample
#print axioms bcl_small
#print axioms bcl_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

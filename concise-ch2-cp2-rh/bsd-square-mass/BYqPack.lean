import BYqPart
import BYqImage

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n q r s t u v : X}
variable {F : X → X → Prop}

/-- The r sources s j + 1 for j below r have disjoint images. If
    each supplies at least r at the same cutoff, their contributions
    give at least r² after removing the prime factors of t. -/
theorem byq_pack (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hq : CountPrime Q e o q)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (qt : ¬ CountDvd Q e o q t)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (ts : CountDvd Q e o t s)
    (hr : rc_count Q e o r) (_nr : ¬ SameRow Q r o)
    (sr : am_mul Q e o s r u) (rr : am_mul Q e o r r v) (hn : rc_count Q e o n)
    (blocks : ∀ m, rc_count Q e o m → ¬ SameRow Q m o → Within Q e o m u →
      BSpAvoid Q e o s m → ∃ H a, BYqPart Q e o F (BYqImage Q e o q m) H ∧
        BOScan Q e o H o n a ∧ Within Q e o r a) :
    (∀ y, BOScan Q e o (BSmSize Q e o F) o n y → Within Q e o v y) ∧
    (∀ y, BOScan Q e o (BSmSize Q e o (BSpRough Q e o t F)) o n y → Within Q e o v y) := by
  let carrier := fun d i => ∃ m, rc_count Q e o m ∧ Within Q e o m d ∧
    BSpAvoid Q e o s m ∧ BYqImage Q e o q m i
  have build : ∃ H a, BYqPart Q e o F (carrier u) H ∧ BOScan Q e o H o n a ∧
      Within Q e o v a := by
    refine rc_induct hr (fun j => Within Q e o j r → ∀ d g, am_mul Q e o s j d →
      am_mul Q e o r j g → ∃ H a, BYqPart Q e o F (carrier d) H ∧
        BOScan Q e o H o n a ∧ Within Q e o g a) ?_ ?_ (bo_inside w) u v sr rr
    · intro j jo _ d g _ rj
      have zero : BOData Q e o (fun _ b => SameRow Q b o) :=
        ⟨fun _ _ _ => ⟨o,am_refl⟩,fun _ _ _ _ bo => .inl (rc_null bo),
          fun _ _ _ _ _ _ _ bo co => am_trans bo (am_rev co)⟩
      have part : BYqPart Q e o F (carrier d) (fun _ b => SameRow Q b o) :=
        ⟨zero,fun _ _ _ _ bo => .inl bo⟩
      obtain ⟨a,scan⟩ := bo_exists w zero (rc_null am_refl) hn
      have go := (am_zero w rj).mpr (.inr jo)
      exact ⟨_,a,part,scan,a,byq_count w part scan,an_swap w ((rc_add_zero w go).mpr am_refl)⟩
    intro j k hj prev jk kr d g sk rk
    obtain ⟨b,hb,sj⟩ := cd_mul w hs hj
    obtain ⟨c,_,rj⟩ := cd_mul w hr hj
    obtain ⟨G,x,left,src,cx⟩ := prev (within_trans w ⟨e,count_one w,jk⟩ kr) b c sj rj
    obtain ⟨m,bm⟩ := (an_group w).reversible.toProbeSum.total b e
    have hm := rc_succ hb bm
    have avoid : BSpAvoid Q e o s m := fun p hp pm ps => bp_odd_one w hp (bhc_signed
      (cd_diff w hp.1 (count_one w) (cd_trans w ps ⟨j,hj,sj⟩) pm bm))
    have bs := ag_distrib w jk sj (am_one_right w (cd_axis w hs)) sk
    have md := bds_harmonic_add w (bo_inside w) (be_pos w hs ns) bm bs
    obtain ⟨H,y,right,dst,ry⟩ := blocks m hm (roc_live w hb bm)
      (within_trans w md (be_mono w hs kr sk sr)) avoid
    have apart : ∀ i, carrier b i → BYqImage Q e o q m i → False := by
      rintro i ⟨l,hl,⟨z,hz,lz⟩,_,li⟩ mi
      have lm := byq_image_unique w hl hm li mi
      exact read_no_back w ⟨e,count_one w,am_one_live w,bm⟩
        ⟨z,hz,(ag_rows w lm am_refl am_refl).mp lz⟩
    have merge : ∀ i, carrier b i ∨ BYqImage Q e o q m i → carrier d i := by
      rintro i (⟨l,hl,lb,ok,li⟩|mi)
      · exact ⟨l,hl,within_trans w lb ⟨s,hs,bs⟩,ok,li⟩
      exact ⟨m,hm,md,avoid,mi⟩
    have part := byq_add w left right apart merge
    obtain ⟨z,scan⟩ := bo_exists w part.1 (rc_null am_refl) hn
    have cr := ag_distrib w jk rj (am_one_right w (cd_axis w hr)) rk
    exact ⟨_,z,part,scan,bds_harmonic_add w cx ry cr (bwy_scan w left.1 right.1 src dst scan)⟩
  obtain ⟨H,a,part,scan,va⟩ := build
  refine ⟨fun _ dst => within_trans w va
    (byq_le w part data (fun _ _ _ _ _ hit => hit) scan dst),?_⟩
  intro y dst
  refine within_trans w va (byq_le w part (bsp_rough_data w data ht nt) ?_ scan dst)
  rintro i b _ _ ⟨m,hm,_,ok,mi⟩ ⟨hb,z,iz,sign⟩
  refine ⟨hb,z,.inr ⟨?_,iz⟩,sign⟩
  intro p hp pi' pt
  exact byq_image_fresh w hq.1 hm mi hp
    (fun pq => qt (cd_move w pt (bhc_prime w hp hq pq) am_refl))
    (fun pm => ok p hp pm (cd_trans w pt ts)) pi'

#print axioms byq_pack
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BXqBudget
import BMagRule
import BCnMass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f i k l n s t u v y z : X}

/-- At index i, the square in the budget fits inside (i+1)(i+2).
    The remaining factor of the clearing gives the harmonic entry. -/
theorem bxy_upper_part (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (budget : BXqBudget Q e o G n k)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) (lim : Within Q e o i n)
    (hy : rc_count Q e o y) (iy : am_mul Q e o i y l)
    (part : BCnPart Q e o G l i t) (ky : am_mul Q e o k y z) : Box Q e o t z := by
  obtain ⟨b,c,u,v,q,r,ib,bc,ic,bu,hq,vq,read,qr⟩ := part
  have hb := rc_succ hi ib
  have hc := rc_succ hb bc
  obtain ⟨d,hd,prod⟩ := cd_mul w hb hc
  obtain ⟨j,hj,dq⟩ := cd_mul w hd hq
  have ij := bhc_assoc w (packet_commute w prod ic bu) dq vq
  have jy := be_order w hi ni hj hy ij iy (bo_inside w)
  obtain ⟨s,hs,ii⟩ := cd_mul w hi hi
  obtain ⟨S,_,ks⟩ := cd_mul w hk hs
  obtain ⟨D,_,kd⟩ := cd_mul w hk hd
  obtain ⟨J,_,kj⟩ := cd_mul w hk hj
  have le : Within Q e o i b := ⟨e,count_one w,ib⟩
  have sd := bmo_mul w hi hc le (within_trans w le ⟨e,count_one w,bc⟩) ii prod
  have cost := be_read w (budget i r hi ni lim read) am_one_left ii ks
  exact be_extent w (be_mono w hk jy kj ky) (bq_box_mul w (be_self w hq)
    (be_extent w (be_mono w hk sd ks kd) cost) qr
    (packet_commute w kd (aq_comm w dq (cd_axis w hq)) kj))

/-- Use the signed budget only on the prefix covered by these two scans. -/
theorem bxy_upper_mass (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (budget : BXqBudget Q e o G n k)
    (hl : rc_count Q e o l) (cover : BACovers Q e o n l)
    (scan : BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o n u)
    (mass : BOScan Q e o (BCnPart Q e o G l) o n s)
    (ku : am_mul Q e o k u v) : Box Q e o s v := by
  have rows := bnp_part w (ba_ones w) hl
  refine mass (fun i r => ∀ u v, Within Q e o i n →
    BOScan Q e o (BNpPart Q e o (BAOnes Q e) l) o i u →
    am_mul Q e o k u v → Box Q e o r v) ?_ ?_ u v (bo_inside w) scan ku
  · intro i r io ro u v _ old ku
    have vo := (am_zero w ku).mpr (.inr (bk_empty w io old))
    exact ⟨o,rc_null am_refl,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev vo)⟩,
      .inl ro⟩
  intro i j r s hi ih ij step u v jn now ku
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  obtain ⟨_,t,part,rt⟩ := step.resolve_right (fun no => no.1 (cd_zero w hj am_refl))
  obtain ⟨a,old⟩ := bo_exists w rows (rc_null am_refl) hi
  obtain ⟨b,ka,_⟩ := am_total w (cd_axis w hk) a
  obtain ⟨y,read⟩ := rows.1 j hj nj
  obtain ⟨hy,jy⟩ := bmag_ones w hl cover j y hj nj jn read
  obtain ⟨z,_,ky⟩ := cd_mul w hk hy
  exact be_plus w (ih a b (within_trans w ⟨e,count_one w,ij⟩ jn) old ka)
    (bxy_upper_part w hk budget hj nj jn hy jy part ky) rt
    (ag_distrib w (bk_next w rows hi ij old read now) ka ky ku)

#print axioms bxy_upper_part
#print axioms bxy_upper_mass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

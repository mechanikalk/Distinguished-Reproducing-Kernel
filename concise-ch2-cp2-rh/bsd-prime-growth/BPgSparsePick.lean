import BHqReturn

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

/-- Retain one copy of each prime of t absent from h.  When that prime
    enters both scans, their totals grow by the same predecessor factor. -/
theorem bpg_sparse_pick (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∀ n u, am_mul Q e o t h n →
      BOScan Q e o (BSpRough Q e o n (BAOnes Q e)) o n u →
      ∃ d a, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
        BOScan Q e o (BSpRough Q e o d (BAOnes Q e)) o d a ∧
        BSpAvoid Q e o h d ∧
        (∀ q, CountPrime Q e o q → CountDvd Q e o q d → CountDvd Q e o q t) ∧
        ∀ x y, am_mul Q e o t a x → am_mul Q e o d u y → Box Q e o x y := by
  refine count_prime_induction w ht nt (fun t =>
    ∀ n u, am_mul Q e o t h n →
      BOScan Q e o (BSpRough Q e o n (BAOnes Q e)) o n u →
      ∃ d a, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
        BOScan Q e o (BSpRough Q e o d (BAOnes Q e)) o d a ∧
        BSpAvoid Q e o h d ∧
        (∀ q, CountPrime Q e o q → CountDvd Q e o q d → CountDvd Q e o q t) ∧
        ∀ x y, am_mul Q e o t a x → am_mul Q e o d u y → Box Q e o x y) ?_ ?_
  · intro j je n u jh scan
    have he := count_one w
    have hj := count_move w he (am_rev je)
    have nj := fun jo => am_one_live w (am_trans (am_rev je) jo)
    have hn := count_mul w hj hh jh
    have nn := aq_live w jh nj nh
    have unit := bo_initial w (cd_zero w he am_refl)
      (bsp_rough_one w hn nn (show BAOnes Q e e e from am_refl))
    have eu := (bds_mono w hn nn he hn (be_pos w hn nn) unit scan).2
    have base := bo_initial w (cd_zero w he am_refl)
      (bsp_rough_one w he (am_one_live w) (show BAOnes Q e e e from am_refl))
    refine ⟨e,e,he,am_one_live w,base,
      fun p hp pe ph => bsp_avoid_unit w h p hp ph pe,
      fun q _ qe => cd_move w qe am_refl (am_rev je),?_⟩
    intro x y jx ey
    have xy := am_congr w am_one_left jx (am_rev je) am_refl
    refine bo_box w xy (be_extent w (within_trans w eu
      (show Within Q e o u y from ?_)) (be_self w he))
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_congr w am_one_left ey am_refl am_refl)⟩
  intro p i j hp hi ni prev pi' n' u' jh scan'
  obtain ⟨n,hn,ih⟩ := cd_mul w hi hh
  have nn := aq_live w ih ni nh
  have pn := bhc_assoc w pi' ih jh
  obtain ⟨u,scan⟩ := bo_exists w (bsp_rough_data w (ba_ones w) hn nn) (rc_null am_refl) hn
  have density := bop_density w hp hn nn pn scan scan'
  obtain ⟨d,a,hd,nd,base,clean,support,old⟩ := prev n u ih scan
  have ij : CountDvd Q e o i j := ⟨p,hp.1,aq_comm w pi' (cd_axis w hi)⟩
  obtain ⟨v,ia,_⟩ := am_total w (cd_axis w hi) a
  obtain ⟨s,du,_⟩ := am_total w (cd_axis w hd) u
  rcases cd_decide w hp.1 hn with hit|miss
  · refine ⟨d,a,hd,nd,base,clean,fun q hq qd => cd_trans w (support q hq qd) ij,?_⟩
    intro x y ja du'
    exact bq_box_mul w (be_self w hp.1) (old v s ia du)
      (bhc_assoc w pi' ia ja) (packet_commute w du (density.1 hit) du')
  have ph : ¬ CountDvd Q e o p h := fun hit =>
    miss (cd_trans w hit ⟨i,hi,aq_comm w ih (cd_axis w hh)⟩)
  have skip : ¬ CountDvd Q e o p i := fun hit => miss (cd_trans w hit ⟨h,hh,ih⟩)
  have missD : ¬ CountDvd Q e o p d := fun pd => skip (support p hp pd)
  obtain ⟨r,hr,rp⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨D₁,hD,pd⟩ := cd_mul w hp.1 hd
  have nD := aq_live w pd hp.2.1 nd
  obtain ⟨A₁,read⟩ := bo_exists w (bsp_rough_data w (ba_ones w) hD nD) (rc_null am_refl) hD
  have ra := (bop_density w hp hd nd pd base read).2 missD r rp
  refine ⟨D₁,A₁,hD,nD,read,?_,?_,?_⟩
  · intro q hq qD
    rcases count_euclid w hq hp.1 hd pd qD with qp|qd
    · exact fun qh => ph (cd_move w qh (bhc_prime w hq hp qp) am_refl)
    exact clean q hq qd
  · intro q hq qD
    rcases count_euclid w hq hp.1 hd pd qD with qp|qd
    · exact cd_trans w qp ⟨i,hi,pi'⟩
    exact cd_trans w (support q hq qd) ij
  intro X₁ Y₁ jA Du
  obtain ⟨R₁,hR,pr⟩ := cd_mul w hp.1 hr
  exact bq_box_mul w (be_self w hR) (old v s ia du)
    (bop_grid w pi' ra pr ia jA) (bop_grid w pd (density.2 miss r rp) pr du Du)

#print axioms bpg_sparse_pick
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

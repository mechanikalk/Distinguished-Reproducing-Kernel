import BCvBase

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


/-- Remove the prime support of h from a multiple t. At a retained
    prime both full periods acquire the same factor p−1. A prime
    already in the combined period multiplies its count by p. Thus
    t times the reduced count stays below d times the combined count. -/
theorem bcv_sparse_period (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∀ n u, am_mul Q e o t h n →
      BOScan Q e o (BSpRough Q e o n (BAOnes Q e)) o n u →
      ∃ d a, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ BSpAvoid Q e o h d ∧ CountDvd Q e o d t ∧
        BOScan Q e o (BSpRough Q e o d (BAOnes Q e)) o d a ∧
        ∀ x y, am_mul Q e o t a x → am_mul Q e o d u y → Box Q e o x y := by
  refine count_prime_induction w ht nt (fun i =>
    ∀ n u, am_mul Q e o i h n →
      BOScan Q e o (BSpRough Q e o n (BAOnes Q e)) o n u →
      ∃ d a, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ BSpAvoid Q e o h d ∧ CountDvd Q e o d i ∧
        BOScan Q e o (BSpRough Q e o d (BAOnes Q e)) o d a ∧
        ∀ x y, am_mul Q e o i a x → am_mul Q e o d u y → Box Q e o x y) ?_ ?_
  · intro j je n u jh scan
    have he := count_one w
    have ne := am_one_live w
    have hj := count_move w he (am_rev je)
    have hn := count_mul w hj hh jh
    have nn := aq_live w jh (fun jo => ne (am_trans (am_rev je) jo)) nh
    have unit := bo_initial w (cd_zero w he am_refl)
      (bsp_rough_one w hn nn (show BAOnes Q e e e from am_refl))
    have eu := (bds_mono w hn nn he hn (be_pos w hn nn) unit scan).2
    refine ⟨e,e,he,ne,fun p hp pe ph => bsp_avoid_unit w h p hp ph pe,
      ⟨j,hj,am_one_left⟩,bo_initial w (cd_zero w he am_refl)
        (bsp_rough_one w he ne (show BAOnes Q e e e from am_refl)),?_⟩
    intro x y jx ey
    have ex := am_congr w am_one_left jx (am_rev je) am_refl
    have uy := am_congr w am_one_left ey am_refl am_refl
    exact bo_box w ex (be_extent w (within_trans w eu
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr uy⟩) (be_self w he))
  intro p i j hp hi ni prev pi' n' u' jh scan'
  obtain ⟨n,hn,ih⟩ := cd_mul w hi hh
  have nn := aq_live w ih ni nh
  have pn := bhc_assoc w pi' ih jh
  obtain ⟨u,scan⟩ := bo_exists w (bsp_rough_data w (ba_ones w) hn nn) (rc_null am_refl) hn
  have density := bop_density w hp hn nn pn scan scan'
  obtain ⟨d,a,hd,nd,clean,di,base,old⟩ := prev n u ih scan
  obtain ⟨v,ia,_⟩ := am_total w (cd_axis w hi) a
  obtain ⟨s,du,_⟩ := am_total w (cd_axis w hd) u
  rcases cd_decide w hp.1 hn with hit|miss
  · have ij : CountDvd Q e o i j := ⟨p,hp.1,aq_comm w pi' (cd_axis w hi)⟩
    refine ⟨d,a,hd,nd,clean,cd_trans w di ij,base,?_⟩
    intro x y ja dy
    exact bq_box_mul w (be_self w hp.1) (old v s ia du)
      (bhc_assoc w pi' ia ja) (packet_commute w du (density.1 hit) dy)
  have ph : ¬ CountDvd Q e o p h := fun hit =>
    miss (cd_trans w hit ⟨i,hi,aq_comm w ih (cd_axis w hh)⟩)
  have pd : ¬ CountDvd Q e o p d := fun hit =>
    miss (cd_trans w (cd_trans w hit di) ⟨h,hh,ih⟩)
  obtain ⟨D₁,hD,add⟩ := cd_mul w hp.1 hd
  have nD := aq_live w add hp.2.1 nd
  obtain ⟨A₁,next⟩ := bo_exists w (bsp_rough_data w (ba_ones w) hD nD) (rc_null am_refl) hD
  obtain ⟨r,hr,rp⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have ra := (bop_density w hp hd nd add base next).2 pd r rp
  have ru := density.2 miss r rp
  obtain ⟨g,hg,dg⟩ := di
  refine ⟨D₁,A₁,hD,nD,(bsp_avoid_mul w hp hd add ph).mpr clean,
    ⟨g,hg,am_compose w add dg pi'⟩,next,?_⟩
  intro x y ja dy
  obtain ⟨l,hl,pr⟩ := cd_mul w hp.1 hr
  exact bq_box_mul w (be_self w hl) (old v s ia du)
    (bop_grid w pi' ra pr ia ja) (bop_grid w add ru pr du dy)

#print axioms bcv_sparse_period
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BOpDensity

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

/-- Regroup the four entries of two products. -/
theorem bop_grid (w : rw_marked Q e o f M D P)
    (pq : am_mul Q e o p q r) (ab : am_mul Q e o a b c)
    (pa : am_mul Q e o p a x) (qb : am_mul Q e o q b y)
    (rc : am_mul Q e o r c z) : am_mul Q e o x y z := by
  obtain ⟨v,qc,_⟩ := am_total w (ad_axis w qb) c
  exact am_compose w pa (packet_commute w qb ab qc) (bhc_assoc w pq qc rc)

/-- Select the first live power of every new prime of t outside h.
    The scan of the units through th pays for t times the reading.
    Repeated primes need no extra choice. -/
theorem bop_pick (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (fac : BBFactors Q e o G)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (rule : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h →
      ∃ b y z r u v, BSlFirst Q e o G p b y ∧ rc_count Q e o z ∧ Box Q e o y z ∧
        rc_count Q e o r ∧ IntrinsicSum Q r e p ∧ am_mul Q e o p z u ∧
        am_mul Q e o b r v ∧ Within Q e o u v)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    ∀ n u, am_mul Q e o t h n →
      BOScan Q e o (BSpRough Q e o n (BAOnes Q e)) o n u →
      ∃ d a, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ G d a ∧ ¬ SameRow Q a o ∧
        BSpAvoid Q e o h d ∧
        (∀ q, CountPrime Q e o q → CountDvd Q e o q d → CountDvd Q e o q t) ∧
        ∀ x y, am_mul Q e o t a x → am_mul Q e o d u y → Box Q e o x y := by
  refine count_prime_induction w ht nt (fun t =>
    ∀ n u, am_mul Q e o t h n →
      BOScan Q e o (BSpRough Q e o n (BAOnes Q e)) o n u →
      ∃ d a, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ G d a ∧ ¬ SameRow Q a o ∧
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
    refine ⟨e,e,he,am_one_live w,one,am_one_live w,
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
  obtain ⟨d,a,hd,nd,da,na,clean,support,old⟩ := prev n u ih scan
  have ij : CountDvd Q e o i j := ⟨p,hp.1,aq_comm w pi' (cd_axis w hi)⟩
  obtain ⟨v,ia,_⟩ := am_total w (cd_axis w hi) a
  obtain ⟨s,du,_⟩ := am_total w (cd_axis w hd) u
  rcases cd_decide w hp.1 hn with hit|miss
  · refine ⟨d,a,hd,nd,da,na,clean,fun q hq qd => cd_trans w (support q hq qd) ij,?_⟩
    intro x y ja du'
    exact bq_box_mul w (be_self w hp.1) (old v s ia du)
      (bhc_assoc w pi' ia ja) (packet_commute w du (density.1 hit) du')
  have ph : ¬ CountDvd Q e o p h := fun hit =>
    miss (cd_trans w hit ⟨i,hi,aq_comm w ih (cd_axis w hh)⟩)
  have skip : ¬ CountDvd Q e o p i := fun hit => miss (cd_trans w hit ⟨h,hh,ih⟩)
  obtain ⟨b,y,z,r,U₁,V₁,first,_,yz,_,rp,pz,br,le⟩ := rule p hp ph
  obtain ⟨hb,nb,_,avoid⟩ := bsl_prime w hp first
  obtain ⟨D₁,hD,bd⟩ := cd_mul w hb hd
  have nD := aq_live w bd nb nd
  obtain ⟨A₁,read⟩ := data.1 D₁ hD nD
  have ya := bsl_product w data one fac hb nb hd nd
    (fun q hq qd qb => avoid i skip q hq qb (support q hq qd)) bd first.1 da read
  refine ⟨D₁,A₁,hD,nD,read,aq_live w ya first.2.1 na,?_,?_,?_⟩
  · intro q hq qD
    rcases count_euclid w hq hb hd bd qD with qb|qd
    · exact avoid h ph q hq qb
    exact clean q hq qd
  · intro q hq qD
    rcases count_euclid w hq hb hd bd qD with qb|qd
    · rcases cd_decide w hp.1 hq.1 with pq|no
      · exact cd_move w (show CountDvd Q e o p j from ⟨i,hi,pi'⟩) (bhc_prime w hp hq pq) am_refl
      exact (avoid q no q hq qb (cd_self w hq.1)).elim
    exact cd_trans w (support q hq qd) ij
  intro X₁ Y₁ jA Du
  obtain ⟨Y₂,py,_⟩ := am_total w (cd_axis w hp.1) y
  have small := be_extent w le (bq_box_mul w (be_self w hp.1) yz py pz)
  exact bq_box_mul w small (old v s ia du)
    (bop_grid w pi' ya py ia jA) (bop_grid w bd (density.2 miss r rp) br du Du)

#print axioms bop_grid
#print axioms bop_pick
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

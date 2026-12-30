import BPzReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {G : X → X → Prop}

/-- At twice the endpoint the total of the magnitudes contains at
    least n copies of the first scan. If the signed magnitude is at
    most the square, the remaining k squares are lost to cancellation
    in that same total. -/
theorem bmc_loss (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hk : rc_count Q e o k) (two : IntrinsicSum Q e e p) (four : am_mul Q e o p p q)
    (ke : IntrinsicSum Q k e j) (qj : am_mul Q e o q j a)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (scan : BOScan Q e o (BSmSize Q e o G) o n u)
    (an' : am_mul Q e o a n x) (le : Within Q e o x u) :
    ∃ m s c d r y, IntrinsicSum Q n n m ∧ BClLoss Q e o G m s d c ∧ am_mul Q e o m m r ∧
      am_mul Q e o k r y ∧ (∃ v, am_mul Q e o j r v ∧ Within Q e o v s) ∧
      (Smaller Q e o r d ∨ Within Q e o y c) := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨m,nm⟩ := plus n n
  have pm := (ri_double w two).mpr nm
  obtain ⟨s,d,c,loss⟩ := bcl_exact w data (count_add w hn hn nm)
    (aq_live w pm (ri_two_live w two) nn)
  have hp := rc_succ (count_one w) two
  have hj := rc_succ hk ke
  obtain ⟨b,hb,sq⟩ := cd_mul w hn hn
  obtain ⟨r,hr,qb⟩ := cd_mul w (count_mul w hp hp four) hb
  obtain ⟨y,_,kr⟩ := cd_mul w hk hr
  obtain ⟨v,_,jr⟩ := cd_mul w hj hr
  obtain ⟨z,nu,_⟩ := am_total w (cd_axis w hn) u
  have nx := packet_commute w an' sq (am_compose w (aq_comm w qj (cd_axis w hj)) qb jr)
  have vs := within_trans w (be_mono w hn le nx nu)
    (bcl_floor w (bmag_size_data w data) (fun _ _ _ _ hit => hit.1) hn nm scan loss.1 nu)
  refine ⟨m,s,c,d,r,y,nm,loss,rr_square_product w four sq pm qb,kr,⟨v,jr,vs⟩,?_⟩
  rcases bsp_compare w loss.2.1.1 (.inl hr) with dr|rd
  · obtain ⟨t,rc'⟩ := plus r c
    have st := bds_harmonic_add w dr (bo_inside w) loss.2.2.2 rc'
    have yr := ad_right w grp ke kr am_one_left jr
    exact .inr (bpg_cancel w (an_swap w yr) rc' (within_trans w vs st))
  exact .inl rd

#print axioms bmc_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

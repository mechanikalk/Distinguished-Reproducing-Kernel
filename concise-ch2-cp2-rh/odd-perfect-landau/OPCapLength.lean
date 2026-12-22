import OPCapShort

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The power at a source divides the full reading of m.
    Since p misses v, its exponent cannot exceed k. -/
theorem op_cap_source (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (pv : ¬ CountDvd Q e o p v) (base : DivisorRead Q e o m c s)
    (va : am_mul Q e o v a s) (src : OPShareSource Q e o p m v x) :
    Within Q e o x k := by
  obtain ⟨q,j,Y,h,W,g,B,hq,tally,_,full,scan,hg,_,_,⟨r,hr,gr⟩,pb,gb⟩ := src
  have hv := count_mul w hg hr gr
  have bs := op_donor_return w base hq tally full scan
    (show CountDvd Q e o B W from ⟨g,hg,aq_comm w gb (cd_axis w (op_period_power_count w hp.1 pb))⟩)
  have ba := op_power_cancel w hp pb hv (op_period_power_count w hp.1 pow) pv va bs
  exact (multiplicity_power_test w hp ((multiplicity_power w hp pow p).1 am_refl) pb).mp ba

/-- From 2i < k ≤ i+tx one has i+1 ≤ tx and hence L ≤ 2tx.
    The source bound x ≤ k makes the quotient of L by x positive.
    Its remainder c and the gap d to x are kept separately. -/
theorem op_cap_length {L T : X} (w : rw_marked Q e o f M D P)
    (pow : rpow_at Q e o p k a) (ke : IntrinsicSum Q k e L)
    (hi : rc_count Q e o i) (ht : rc_count Q e o t) (hx : rc_count Q e o x)
    (tx : am_mul Q e o t x g) (ig : IntrinsicSum Q i g l) (kl : Within Q e o k l)
    (ii : IntrinsicSum Q i i z) (tt : IntrinsicSum Q t t T)
    (xk : Within Q e o x k) (long : Smaller Q e o z k) :
    ∃ u c d m, rc_count Q e o u ∧ (¬ SameRow Q u o) ∧ rc_count Q e o c ∧
      rc_count Q e o d ∧ (¬ SameRow Q d o) ∧ am_mul Q e o u x m ∧
      IntrinsicSum Q m c L ∧ IntrinsicSum Q c d x ∧ Within Q e o u T := by
  have hg := count_mul w ht hx tx
  have low := (op_bound w hg hi).resolve_left
    (fun gi => read_no_back w long (within_trans w kl ((op_shift w ig ii).mpr gi)))
  have nx : ¬ SameRow Q x o := by
    intro xo
    have go := (am_zero w tx).mpr (.inr xo)
    exact read_no_back w low ⟨i,hi,an_swap w ((rc_add_zero w go).mpr am_refl)⟩
  obtain ⟨j,ie⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨b,le⟩ := (an_group w).reversible.toProbeSum.total l e
  have lb := (op_shift w (an_swap w ke) (an_swap w le)).mpr kl
  have gj := az_rotate w (an_swap w ig) ie le
  have hT := count_add w ht ht tt
  obtain ⟨y,_,ty⟩ := cd_mul w hT hx
  have by' := (op_shift w gj (ad_right w (an_group w) tt tx tx ty)).mpr (op_many_succ w low ie)
  obtain ⟨u,c,hu,hc,cx,m,xu,mc⟩ := residue_exists w (rc_succ (rpow_count pow) ke) hx nx
  have nu : ¬ SameRow Q u o := by
    intro uo
    have cl := (rc_add_zero w ((am_zero w xu).mpr (.inr uo))).mp (an_swap w mc)
    exact read_no_back w cx (within_trans w xk
      ⟨e,count_one w,(ag_rows w am_refl am_refl (am_rev cl)).mp ke⟩)
  have my := within_trans w (show Within Q e o m L from ⟨c,hc,mc⟩) (within_trans w lb by')
  obtain ⟨d,hd,nd,cd⟩ := cx
  exact ⟨u,c,d,m,hu,nu,hc,hd,nd,aq_comm w xu (cd_axis w hu),mc,cd,
    op_limit_cancel w hx nx hu hT xu (aq_comm w ty (cd_axis w hx)) my⟩

#print axioms op_cap_source
#print axioms op_cap_length
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

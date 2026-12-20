import CountExponent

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

theorem length_zero (w : rw_marked Q e o f M D P) :
    CountLength Q e o x o ↔ SameRow Q x e := by
  refine ⟨?_,fun xe => tally_start xe am_refl⟩
  intro t
  obtain ⟨hx,nx⟩ := tally_input w t
  rcases hs_row_cases w x e with xe|ux
  · exact xe
  obtain ⟨p,hp,a,ha,pa⟩ := count_prime_factor w hx nx ux
  obtain ⟨j,k,tj,ke,jk⟩ := tally_strip w (length_weight w) t hp ha pa
  exact (roc_live w (tally_output w (length_weight w) tj)
    ((ag_rows w am_refl ke am_refl).mp jk) am_refl).elim

/-- The paths of length one recover exactly the prime rows. -/
theorem length_prime (w : rw_marked Q e o f M D P) :
    CountLength Q e o x e ↔ CountPrime Q e o x := by
  constructor
  · intro t
    obtain ⟨hx,nx⟩ := tally_input w t
    have ux : ¬ SameRow Q x e := fun xe => am_one_live w (tally_unit w t xe)
    obtain ⟨p,hp,a,ha,pa⟩ := count_prime_factor w hx nx ux
    obtain ⟨n,k,tn,ke,nk⟩ := tally_strip w (length_weight w) t hp ha pa
    have no := rc_injective w ((ag_rows w am_refl ke am_refl).mp nk)
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 am_refl
    have ae := (length_zero w).mp (tally_move w tn am_refl no)
    have xp := am_congr w pa (am_one_right w (cd_axis w hp.1)) am_refl ae
    refine ⟨hx,nx,ux,?_⟩
    exact fun a b ha hb ab => hp.2.2.2 a b ha hb (am_move w ab am_refl am_refl xp)
  intro hp
  exact tally_push w hp am_refl (tally_start am_refl am_refl)
    (am_one_right w (cd_axis w hp.1)) ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1

/-- A repeated step and a different step. The two routes end on the
    same row even though their first moves are distinguishable. -/
theorem motion_example (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q) (pq : ¬ SameRow Q p q)
    (two : IntrinsicSum Q e e n) (three : IntrinsicSum Q n e m) :
    ∃ a b x, CountMotion Q e o p e p ∧ CountMotion Q e o q e q ∧
      CountMotion Q e o p p a ∧ CountMotion Q e o q a x ∧
      CountMotion Q e o p q b ∧ CountMotion Q e o p b x ∧
      CountLength Q e o x m ∧ CountMultiplicity Q e o p x n ∧ CountMultiplicity Q e o q x e := by
  obtain ⟨a,ha,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨b,hb,pq'⟩ := cd_mul w hp.1 hq.1
  obtain ⟨x,_,aq⟩ := cd_mul w ha hq.1
  obtain ⟨v,_,pv⟩ := cd_mul w hp.1 hb
  have px := am_move w pv am_refl am_refl (am_rev (am_assoc w pp pq' aq pv))
  have qa := aq_comm w aq (cd_axis w hq.1)
  have rp := cd_axis w hp.1
  have rq := cd_axis w hq.1
  refine ⟨a,b,x,(count_motion_iff w).mpr ⟨hp,am_one_right w rp⟩,
    (count_motion_iff w).mpr ⟨hq,am_one_right w rq⟩,(count_motion_iff w).mpr ⟨hp,pp⟩,
    (count_motion_iff w).mpr ⟨hq,qa⟩,(count_motion_iff w).mpr ⟨hp,pq'⟩,
    (count_motion_iff w).mpr ⟨hp,px⟩,?_,?_,?_⟩
  · have lp := (length_prime w).mpr hp
    exact tally_product w (tally_product w lp lp pp two) ((length_prime w).mpr hq) aq three
  · have pa := (multiplicity_power w hp
      (rpow_add w (rpow_one w rp) (rpow_one w rp) two pp) p).1 am_refl
    exact tally_push w hq (.inr ⟨fun qp => pq (am_rev qp),am_refl⟩) pa qa
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) n).2
  have pa := (multiplicity_power w hp
    (rpow_add w (rpow_one w rp) (rpow_one w rp) two pp) q).2 pq
  exact tally_push w hq (.inl ⟨am_refl,am_refl⟩) pa qa
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1

#print axioms length_zero
#print axioms length_prime
#print axioms motion_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

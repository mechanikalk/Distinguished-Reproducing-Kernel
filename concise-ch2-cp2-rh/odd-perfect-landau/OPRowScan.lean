import OPRowCube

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

/-- At zero shift a unit flux stays on the unit row. Read the new
    amplitude by taking one step from the norm times the old amplitude. -/
theorem op_step_zero (w : rw_marked Q e o f M D P)
    (step : NormStep Q e o o n u h y j) (he : SameRow Q h e) :
    SameRow Q j e ∧ ∃ v, am_mul Q e o n u v ∧ IntrinsicSum Q v e y := by
  obtain ⟨a,v,ou,ha,nu,vj⟩ := step
  have ao := (am_zero w ou).mpr (.inl am_refl)
  have je := (an_group w).single ((ag_rows w he ao am_refl).mp ha)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2
  exact ⟨je,v,nu,(ag_rows w am_refl je am_refl).mp vj⟩

/-- The scaled output of the repeated prefix agrees with the
    independently scanned sum at the square. -/
theorem op_prefix_square (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pp : am_mul Q e o p p r)
    (power : DivisorRead Q e o r c s)
    (one : NormStep Q e o o p e e u h) (two : NormStep Q e o o p u h y j) :
    SameRow Q j e ∧ SameRow Q y s := by
  obtain ⟨d,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  have pow := rpow_succ (rpow_one w (cd_axis w hp.1)) ee pp
  obtain ⟨a,b,pe,pa,be⟩ := op_square_terms w ee hp pow power am_refl
  obtain ⟨he,_⟩ := op_step_zero w one am_refl
  obtain ⟨je,_,pv,ve⟩ := op_step_zero w two he
  have ua := continuant_first w one ((an_group w).reversible.toProbeSum.zero (ra_origin w) p).2 pe
  have vb := am_congr w pv pa am_refl ua
  exact ⟨je,(an_group w).single ((ag_rows w vb am_refl am_refl).mp ve) be⟩

/-- The first order supplies q times the prefix sum plus one.
    Add just the prefix sum less its unit to recover the entire scan. -/
theorem op_append_scan (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (free : ¬ CountDvd Q e o q r) (rq : am_mul Q e o r q v)
    (power : DivisorRead Q e o r c s) (read : DivisorRead Q e o v j t)
    (ke : IntrinsicSum Q k e s) (qs : am_mul Q e o q s a) (ae : IntrinsicSum Q a e b) :
    IntrinsicSum Q b k t := by
  have qr := aq_comm w rq (cd_axis w hq.1)
  obtain ⟨_,mul,sum⟩ := op_recurrence w hq (rpow_one w (cd_axis w hq.1)) free qr qr power power read
  have at' := (ag_rows w (am_congr w mul qs am_refl am_refl) am_refl am_refl).mp sum
  exact an_swap w (az_rotate w ke (an_swap w ae) (an_swap w at'))

theorem op_distinct_free (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q) (ne : ¬ SameRow Q p q) :
    ¬ CountDvd Q e o q p := by
  rintro ⟨k,hk,qk⟩
  have ke := (hp.2.2.2 q k hq.1 hk qk).resolve_left hq.2.2.1
  exact ne (am_congr w qk (am_one_right w (cd_axis w hq.1)) am_refl ke)

#print axioms op_step_zero
#print axioms op_prefix_square
#print axioms op_append_scan
#print axioms op_distinct_free
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

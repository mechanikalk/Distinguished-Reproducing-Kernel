import OPCycleCoefficient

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

/-- A unit modulo r that returns modulo the square at an exponent
    missing r is already a unit row equal to one modulo the square. -/
theorem op_free_lift (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (rr : am_mul Q e o r r t)
    (hx : rc_count Q e o x) (xe : CongruentCount Q e o r x e)
    (period : OPFreePeriod Q e o r t x) : CongruentCount Q e o t x e := by
  have ht := count_mul w hr.1 hr.1 rr
  have nt := aq_live w rr hr.2.1 hr.2.1
  obtain ⟨i,a,xa⟩ := residue_exists w hx ht nt
  obtain ⟨j,b,eb⟩ := residue_exists w (count_one w) ht nt
  rcases hs_row_cases w a b with ab|miss
  · exact ⟨i,j,b,residue_move w xa ab,eb⟩
  obtain ⟨k,y,free,pow,back⟩ := period
  refine (free (op_return_once w hr rr hx xe ?_ pow back)).elim
  rintro ⟨u,v,z,xz,ez⟩
  exact miss (am_trans (residue_unique w ht xa xz).2 (residue_unique w ht ez eb).2)

/-- When x = ym, compare powers at the same exponent. If both
    give one modulo r and the rest m has a free period, the
    powers agree also modulo r². -/
theorem op_free_equal (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (rr : am_mul Q e o r r t)
    (hm : rc_count Q e o m) (ym : am_mul Q e o y m x)
    (xh : rpow_at Q e o x h a) (yh : rpow_at Q e o y h b)
    (ae : CongruentCount Q e o r a e) (be : CongruentCount Q e o r b e)
    (period : OPFreePeriod Q e o r t m) : CongruentCount Q e o t a b := by
  have ht := count_mul w hr.1 hr.1 rr
  have nt := aq_live w rr hr.2.1 hr.2.1
  obtain ⟨u,_,mh,_⟩ := rpow_total w (cd_axis w hm) (rpow_count xh)
  have hu := op_period_power_count w hm mh
  have bu := (rpow_product w ym yh mh).mp xh
  have au := residue_mul w hr.1 hr.2.1 be (residue_refl w hu hr.1 hr.2.1) bu am_one_left
  have ue := residue_trans w hr.1 (residue_symm au) ae
  obtain ⟨k,c,free,mk,ce⟩ := period
  obtain ⟨v,uk,ve⟩ := op_period_swap w ht nt mh mk ce
  have ut := op_free_lift w hr rr hu ue ⟨k,v,free,uk,ve⟩
  have hb := (residue_counts w hr.1 be).1
  exact residue_mul w ht nt (residue_refl w hb ht nt) ut bu (am_one_right w (cd_axis w hb))

#print axioms op_free_lift
#print axioms op_free_equal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

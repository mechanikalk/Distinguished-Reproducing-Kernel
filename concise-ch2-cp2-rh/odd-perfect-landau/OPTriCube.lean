import OPTriFinish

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

/-- A square supplying r at length three returns at the
    same length as its base. -/
theorem op_tri_cube (w : rw_marked Q e o f M D P)
    (three : IntrinsicSum Q d e t) (hr : CountPrime Q e o r)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q d y)
    (scan : DivisorRead Q e o y i c) (rc : CountDvd Q e o r c) :
    ∃ a, rpow_at Q e o y t a ∧ CongruentCount Q e o r a e := by
  obtain ⟨z,_,qy⟩ := cd_mul w hq.1 (op_period_power_count w hq.1 full)
  have ze := (op_power_hit w hq hr full scan qy three).1.mpr (.inr rc)
  exact op_period_swap w hr.1 hr.2.1 full (rpow_succ full three qy) ze

/-- After removing both mixed squares, the remaining part
    of X also returns at length three modulo r. -/
theorem op_tri_cube_rest (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (xe : CongruentCount Q e o r x e)
    (qy : am_mul Q e o q y z) (hv : rc_count Q e o v) (zv : am_mul Q e o z v x)
    (qt : rpow_at Q e o q t a) (ae : CongruentCount Q e o r a e)
    (yt : rpow_at Q e o y t b) (be : CongruentCount Q e o r b e) :
    ∃ c, rpow_at Q e o v t c ∧ CongruentCount Q e o r c e := by
  obtain ⟨c,_,vt,_⟩ := rpow_total w (cd_axis w hv) (rpow_count qt)
  have hc := op_period_power_count w hv vt
  obtain ⟨u,_,ab⟩ := cd_mul w (residue_counts w hr.1 ae).1 (residue_counts w hr.1 be).1
  have ue := residue_mul w hr.1 hr.2.1 ae be ab am_one_left
  obtain ⟨s,_,uc⟩ := cd_mul w (residue_counts w hr.1 ue).1 hc
  have sc := residue_mul w hr.1 hr.2.1 ue (residue_refl w hc hr.1 hr.2.1) uc am_one_left
  have xt := (rpow_product w zv ((rpow_product w qy qt yt).mpr ab) vt).mpr uc
  exact ⟨c,vt,residue_trans w hr.1 (residue_symm sc) (op_unit_power w hr xe xt)⟩

#print axioms op_tri_cube
#print axioms op_tri_cube_rest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

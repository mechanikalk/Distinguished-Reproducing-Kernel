import OPSource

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

/-- An odd multiplicity forces an even power reading, hence an even
    total. The power used is the complete one in the original scan. -/
theorem op_supplies (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (hp : CountPrime Q e o p) (tk : CountMultiplicity Q e o p n k)
    (ok : ¬ CountDvd Q e o d k) : CountDvd Q e o d s := by
  obtain ⟨l,a,m,h,b,j,u,tl,pow,_,_,power,base,_,bu⟩ := op_split_read w hp read
  have pn := (multiplicity_support w hp tk).mpr
    (fun ko => ok (cd_zero w (rc_succ (count_one w) two) ko))
  have op' : ¬ CountDvd Q e o d p := fun dp => odd (cd_trans w dp pn)
  have lk := tally_unique w (hit_weight w p) tl tk
  have db := (op_power_parity w two hp op' pow power).mpr
    (fun dl => ok (cd_move w dl am_refl lk))
  exact cd_trans w db ⟨u,(count_read_counts w base.2).2.2,bu⟩

/-- An odd endpoint has odd divisor sum exactly when it is a square.
    In the forward direction the proof constructs the root. -/
theorem op_square_read (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n) :
    (¬ CountDvd Q e o d s) ↔ ∃ y, rc_count Q e o y ∧ am_mul Q e o y y n := by
  have hd := rc_succ (count_one w) two
  constructor
  · intro no
    apply op_all_pairs w two (count_read_counts w read.2).1 read.1
    intro p k hp tk
    exact (cd_decide w hd (tally_output w (hit_weight w p) tk)).resolve_right
      (fun ok => no (op_supplies w two read odd hp tk ok))
  rintro ⟨y,hy,yy⟩ ds
  obtain ⟨p,k,_,tk,ok⟩ := op_even_source w two read odd ds
  have ny : ¬ SameRow Q y o := fun yo => read.1 ((am_zero w yy).mpr (.inl yo))
  obtain ⟨j,tj⟩ := tally_exists w (hit_weight w p) hy ny
  have hj := tally_output w (hit_weight w p) tj
  obtain ⟨l,_,dj⟩ := cd_mul w hd hj
  have jj := ad_right w (an_group w) two am_one_left am_one_left dj
  have lk := tally_unique w (hit_weight w p) (tally_product w tj tj yy jj) tk
  exact ok ⟨j,hj,am_move w dj am_refl am_refl lk⟩

#print axioms op_supplies
#print axioms op_square_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

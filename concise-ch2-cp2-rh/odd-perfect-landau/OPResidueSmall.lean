import OPResidueWhole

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

/-- The first reading misses r, so the second carries the entire power.
    After cancellation the first reading divides the cofactor. A nonunit
    endpoint lies strictly below its reading, and the unit case follows
    from the cofactor itself being a nonunit. -/
theorem op_residue_small {f' : X} (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (read : DivisorRead Q e o n c s) (ne : ¬ SameRow Q u e) (hu : rc_count Q e o u)
    (au : am_mul Q e o a u s) (yb : am_mul Q e o y b n)
    (first : DivisorRead Q e o y i f') (last : DivisorRead Q e o b j v)
    (fv : am_mul Q e o f' v s) (rf : ¬ CountDvd Q e o r f') :
    CountDvd Q e o f' u ∧ Smaller Q e o y u := by
  obtain ⟨hy,_,hf⟩ := count_read_counts w first.2
  obtain ⟨hb,_,hv⟩ := count_read_counts w last.2
  have ns := (divisor_prefix_live w (count_mul w hy hb yb) read.2 read.1).2
  have nu : ¬ SameRow Q u o := fun uo => ns ((am_zero w au).mpr (.inr uo))
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hr pow r).1 am_refl)
  obtain ⟨t,ht,at'⟩ := op_power_cancel w hr pow hf hv rf fv ⟨u,hu,au⟩
  obtain ⟨z,_,ft⟩ := cd_mul w hf ht
  have za := am_compose w ft (aq_comm w at' (cd_axis w ht)) fv
  have zu := (am_cancel w na (aq_comm w za (cd_axis w ha)) au).mpr am_refl
  have fu : CountDvd Q e o f' u := ⟨t,ht,am_move w ft am_refl am_refl zu⟩
  refine ⟨fu,?_⟩
  rcases hs_row_cases w y e with ye|nye
  · exact cd_drop w hy hu nu (am_move w am_one_left (am_rev ye) am_refl am_refl) ne
  exact (op_bound w hu hy).resolve_left fun uy =>
    read_no_back w (op_isolate_sum w first nye) (within_trans w (divisor_within w hf nu fu) uy)

#print axioms op_residue_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

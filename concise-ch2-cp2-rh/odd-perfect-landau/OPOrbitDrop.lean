import OPOrbitLength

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


/-- The doubled upper bound on j is even, while L has the class
    of the odd first reading. This gives j ≤ k. Equality of the
    two prime lengths would put the smaller prime h < r into the
    prime reading p ≥ r. -/
theorem op_orbit_drop {A L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (odd : ¬ CountDvd Q e o d r) (pow : rpow_at Q e o r k A)
    (first : DivisorRead Q e o A i b) (hp : CountPrime Q e o p)
    (op' : ¬ CountDvd Q e o d p) (bp : SameRow Q b p)
    (ke : IntrinsicSum Q k e L) (hL : CountPrime Q e o L)
    (_hl : rc_count Q e o l) (le : IntrinsicSum Q l e r)
    (_hj : rc_count Q e o j) (je : IntrinsicSum Q j e h)
    (hh : CountPrime Q e o h) (hl' : CountDvd Q e o h l)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (length : SameRow Q x e ∧ Within Q e o j k ∨
      (¬ SameRow Q x e) ∧ ∃ u v U', rc_count Q e o u ∧ am_mul Q e o u x v ∧
        IntrinsicSum Q u u U' ∧ Within Q e o j U' ∧ Within Q e o v L) :
    Smaller Q e o h L := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have bl := op_power_residue w hr pow first hd nd (op_odd w two hr.1 odd) ke
  have oL : ¬ CountDvd Q e o d L := fun dl =>
    op' (cd_move w (residue_dvd_transport w hd (residue_symm bl) dl) am_refl bp)
  have jk : Within Q e o j k := by
    rcases length with ⟨_,jk⟩|⟨ne,u,v,U',hu,ux,uu,ju,vl⟩
    · exact jk
    have dx := op_twice w one nx ⟨x,hx,am_one_left⟩ ne two
    have du := (ri_double w two).mpr uu
    have uv := op_within_mul w hu dx (aq_comm w du (cd_axis w hu)) ux
    exact within_trans w ju ((odd_upper w ke (within_trans w uv vl)).resolve_right
      fun eq => oL ⟨u,hu,am_move w du am_refl am_refl eq⟩)
  have hle := (op_shift w (an_swap w je) (an_swap w ke)).mpr jk
  refine (op_bound w hL.1 hh.1).resolve_left fun lh => ?_
  have eq := count_bound_antisymm w hle lh
  have nl : ¬ SameRow Q l o := fun lo =>
    hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  have low := pairing_below w le (divisor_within w hh.1 nl hl')
  obtain ⟨a,ha,ha'⟩ := hl'
  have re := residue_symm (residue_add_multiple w one hh.1 hh.2.1 ha ha' (an_swap w le))
  have lb := residue_symm (op_power_residue w hr pow first hh.1 hh.2.1 re ke)
  have hb := residue_dvd_transport w hh.1 lb (cd_move w (cd_self w hh.1) am_refl eq)
  have hit := cd_move w hb am_refl bp
  have nk : ¬ SameRow Q k o := fun ko =>
    hL.2.2.1 (am_rev ((rc_add_zero w ko).mp (an_swap w ke)))
  obtain ⟨t,ht,te⟩ := (rc_cases (rpow_count pow)).resolve_left nk
  have ra := op_cap_envelope_exp w hr.1 hr.2.1 (rpow_one w (cd_axis w hr.1)) pow
    ⟨t,ht,an_swap w te⟩
  exact op_distinct_free w hp hh (fun ph => read_no_back w low
    (within_trans w ra (within_trans w (op_sum_bound w first)
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans bp ph)⟩))) hit

#print axioms op_orbit_drop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

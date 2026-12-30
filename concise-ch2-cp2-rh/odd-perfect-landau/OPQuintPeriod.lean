import OPQuintRule

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- When there is no exact donor, the product and the
    chosen prime in it both return at lengths missing r. -/
theorem op_quint_period {s' : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (ht : CountPrime Q e o t)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (rr : am_mul Q e o r r p)
    (base : DivisorRead Q e o m c s') (rest : CountDvd Q e o s' a)
    (none : ¬ OPExactDonor Q e o r m) :
    OPFreePeriod Q e o r p m ∧ (CountDvd Q e o t m → OPFreePeriod Q e o r p t) := by
  refine ⟨(op_pure_period w two hr rd pow rr base rest).resolve_left none,?_⟩
  intro tm
  obtain ⟨j,l,g,i',v',f',u',tl,tj',_,_,other,tail,_,vu⟩ := op_split_read w ht base
  have va := cd_trans w (show CountDvd Q e o v' s' from ⟨u',(count_read_counts w tail.2).2.2,vu⟩) rest
  have rv := op_donor_power_hit w hr pow ht tj' other ((multiplicity_support w ht tl).mp tm) va
  have ne : ¬ SameRow Q v' e := by
    intro eq
    obtain ⟨u'',hu,ru⟩ := cd_move w rv am_refl eq
    exact hr.2.2.1 (factor_one w hr.1 hu ru).1
  have vr : ¬ SameRow Q v' r := fun eq => none ⟨t,j,l,i',v',ht,tm,tl,tj',other,eq⟩
  have pv := (op_pure_twice w hr pow rr (count_read_counts w other.2).2.2 va ne).resolve_left vr
  obtain ⟨l',je⟩ := (an_group w).reversible.toProbeSum.total j e
  exact op_mixed_free_base w hr rr ht tj' other pv je
    (op_donor_length_free w two hr rd pow ht tj' other je va)

#print axioms op_quint_period
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

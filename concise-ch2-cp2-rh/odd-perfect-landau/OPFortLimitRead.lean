import OPFortLimitMultiplier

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

/-- For two powers of the same prime the geometric identities
    compare their whole readings after one common cancellation. -/
theorem op_fort_compare (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a) (full : rpow_at Q e o p j b)
    (first : DivisorRead Q e o a i x) (last : DivisorRead Q e o b h y)
    (ab : Within Q e o a b) : Within Q e o x y := by
  obtain ⟨r,hr,re⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have nr : ¬ SameRow Q r o := fun ro => hp.2.2.1 (am_rev ((rc_add_zero w ro).mp (an_swap w re)))
  obtain ⟨ha,_,hx⟩ := count_read_counts w first.2
  obtain ⟨hb,_,hy⟩ := count_read_counts w last.2
  obtain ⟨u,_,pa⟩ := cd_mul w hp.1 ha
  obtain ⟨v,_,pb⟩ := cd_mul w hp.1 hb
  obtain ⟨l,_,rx⟩ := cd_mul w hr hx
  obtain ⟨m,_,ry⟩ := cd_mul w hr hy
  have le := op_geometric w hp pow first re pa rx
  have me := op_geometric w hp full last re pb ry
  exact op_limit_cancel w hr nr hx hy rx ry
    ((op_shift w (an_swap w le) (an_swap w me)).mp (op_within_mul w hp.1 ab pa pb))

/-- Removing the largest term leaves exactly the divisor sum
    at the preceding power. In particular this retains a/p. -/
theorem op_fort_tail (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a) (nk : ¬ SameRow Q k o)
    (first : DivisorRead Q e o a i b) :
    ∃ x j y, rc_count Q e o x ∧ (¬ SameRow Q x o) ∧ am_mul Q e o p x a ∧
      DivisorRead Q e o x j y ∧ IntrinsicSum Q a y b := by
  obtain ⟨l,hl,le⟩ := (rc_cases (rpow_count pow)).resolve_left nk
  obtain ⟨x,_,prev,_⟩ := rpow_total w (cd_axis w hp.1) hl
  have px := (rpow_step w prev le).mp pow
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hp prev p).1 am_refl)
  obtain ⟨j,y,scan,_,hy,_⟩ := divisor_read_exists w hx nx
  have unit := am_one_right w (cd_axis w (count_read_counts w first.2).1)
  have free : ¬ CountDvd Q e o p e := by
    rintro ⟨u,hu,pu⟩
    exact hp.2.2.1 (factor_one w hp.1 hu pu).1
  obtain ⟨v,py,ve⟩ := op_recurrence w hp pow free unit px (readings_unit w).1 scan first
  obtain ⟨r,hr,re⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨z,_,ry⟩ := cd_mul w hr hy
  have ze := op_geometric w hp prev scan re px ry
  have zy := ad_right w (an_group w) re ry am_one_left py
  exact ⟨x,j,y,hx,nx,px,scan,an_swap w (az_rotate w (an_swap w zy) ze ve)⟩

#print axioms op_fort_compare
#print axioms op_fort_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

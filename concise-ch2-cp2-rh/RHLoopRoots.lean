import RHDoublePass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g h : X}

/-- Negativity in the recovered order, including exclusion of zero. -/
theorem trace_negative (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rz : Aligned Q e z) (path : PathTrace Q e o S K L z b o) :
    ∃ a, ro_positive Q e o a ∧ IntrinsicSum Q z a o := by
  obtain ⟨real,ns⟩ := trace_energy w pin hi eq k' l' rz path
  rcases ro_trichotomy w real with zero|pos|neg
  · exact (ns (ro_transport w ro_zero (am_rev zero))).elim
  · exact (ns pos.1).elim
  exact neg

/-- A first trace root, using the prime 1+i of norm two. The shift
    satisfies 2+(1+z)=0. The single step is taken from the unit. -/
theorem first_trace (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ p n s c z d, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
      PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ Casimir Q e o s c ∧
      IntrinsicSum Q c e z ∧ IntrinsicSum Q e z d ∧ IntrinsicSum Q n d o ∧
      PathTrace Q e o S K L z p o := by
  obtain ⟨p,n,_,_,_,s,c,z,d,ei,ee,hp,pn,_,_,_,_,cs,shift,ez,nd,_⟩ :=
    first_packet w pin hi eq k' l'
  have edge := edge_of_prime w pin hi eq k' l' hp (unit_one w hi).1 (am_one_live w)
    (am_one_right w (gaussian_axis w hp.1)) pn
  have rn := norm_aligned w pn
  have rz := az_diff_axis w am_unit (az_diff_axis w rn (am_null w) nd) ez
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have one : NormStep Q e o z n e e o d :=
    ⟨z,n,am_one_right w rz,ez,am_one_right w rn,nd⟩
  have start : Columns Q e o S K L z e e e o e := fun _ init _ => init
  exact ⟨p,n,s,c,z,d,ei,ee,hp,pn,cs,shift,ez,nd,o,d,e,e,
    columns_step start edge one (second_start w rz rn),o,(zero e).1,(zero o).1⟩

#print axioms trace_negative
#print axioms first_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import RHBounds
import RHImmediate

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

/-- For a nonzero product, a nonunit cofactor gives a strict norm gap.
    The same count witnesses the bound for the finite coordinate search. -/
theorem factor_size (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : Gaussian Q e o i x) (hy : Gaussian Q e o i y) (nz : ¬ SameRow Q z o)
    (xy : am_mul Q e o x y z) (zn : NormAt Q e o z n) (nu : ¬ LatticeUnit Q e o i y) :
    ∃ m, NormAt Q e o x m ∧ rc_count Q e o m ∧ Smaller Q e o m n ∧ Within Q e o m n := by
  obtain ⟨m,xm,hm⟩ := gaussian_norm w hi hx
  obtain ⟨k,yk,hk⟩ := gaussian_norm w hi hy
  have mk := norm_mul w xm yk xy zn
  have nn := fun h => nz ((norm_zero w zn).mp h)
  have nm := fun h => nn ((am_zero w mk).mpr (.inl h))
  have nk := fun h => nn ((am_zero w mk).mpr (.inr h))
  obtain ⟨a,ha,ak⟩ := (rc_cases hk).resolve_left nk
  have na : ¬ SameRow Q a o := by
    intro ao
    have ke := am_rev ((rc_add_zero w ao).mp (an_swap w ak))
    obtain ⟨b,yb,prod⟩ := yk
    exact nu ((unit_iff_norm w hi hy).mpr ⟨b,yb,am_move w prod am_refl am_refl ke⟩)
  obtain ⟨v,ma,_⟩ := am_total w (ad_axis w mk) a
  have hv := count_mul w hm ha ma
  have nv : ¬ SameRow Q v o := fun vo => ((am_zero w ma).mp vo).elim nm na
  have mv := ag_distrib w (an_swap w ak) (am_one_right w (ad_axis w mk)) ma mk
  exact ⟨m,xm,hm,⟨v,hv,nv,mv⟩,v,hv,mv⟩

/-- In a product of norm one both factors already have norm one. -/
theorem product_unit (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : Gaussian Q e o i x) (hy : Gaussian Q e o i y)
    (xy : am_mul Q e o x y z) (unit : LatticeUnit Q e o i z) :
    LatticeUnit Q e o i x ∧ LatticeUnit Q e o i y := by
  obtain ⟨m,xm,hm⟩ := gaussian_norm w hi hx
  obtain ⟨k,yk,hk⟩ := gaussian_norm w hi hy
  obtain ⟨me,ke⟩ := factor_one w hm hk (norm_mul w xm yk xy (unit_norm w hi unit))
  obtain ⟨a,xa,ax⟩ := xm
  obtain ⟨b,yb,by'⟩ := yk
  exact ⟨(unit_iff_norm w hi hx).mpr ⟨a,xa,am_move w ax am_refl am_refl me⟩,
    (unit_iff_norm w hi hy).mpr ⟨b,yb,am_move w by' am_refl am_refl ke⟩⟩

#print axioms factor_size
#print axioms product_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

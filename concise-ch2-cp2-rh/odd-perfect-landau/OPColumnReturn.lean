import OPDoubleBandSeparate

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

/-- Send the unit to the point one turn off x. Follow the inverse
    partner from the unit, then apply the original motion. Retain
    every name of the resulting row. -/
def OPColumnReturn (Q : X → X → Prop) (e i x n : X) : Prop :=
  ∃ A B z t v, IntrinsicSum Q x i z ∧ pmv_pair Q A B ∧ A e z ∧ B t e ∧
    A t v ∧ SameRow Q v n

/-- The point and both motions exist. All choices return exactly
    the same row. No primality hypothesis enters this comparison. -/
theorem op_column_return (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n) :
    ∀ p, OPColumnReturn Q e i x p ↔ SameRow Q n p := by
  have ie := am_one_right w (turn_axis w hi)
  have one : Whole Q e o e := .inl (count_one w)
  have norm : ∀ z, IntrinsicSum Q x i z → NormAt Q e o z n :=
    fun _ xi => (norm_squares w hi (.inl hx) one ie xi xx am_one_left ae).1
  intro p
  constructor
  · rintro ⟨A,B,z,t,v,xi,pair,ez,te,tv,vp⟩
    have zn : NormAt Q e o z v :=
      ⟨t,.inr ⟨A,B,pair,ez,te⟩,am_of (am_exact w pair) ez tv⟩
    exact am_trans (norm_unique w (norm z xi) zn) vp
  intro np
  obtain ⟨z,xi⟩ := (an_group w).reversible.toProbeSum.total x i
  have zn := norm z xi
  have nz : ¬ SameRow Q z o := fun zo =>
    roc_live w (count_mul w hx hx xx) ae ((norm_zero w zn).mpr zo)
  obtain ⟨t,zt,_⟩ := id zn
  obtain ⟨A,B,pair,ez,te⟩ := zt.resolve_left (fun both => nz both.1)
  obtain ⟨v,tv⟩ := pair.1.1 t
  have zv : NormAt Q e o z v :=
    ⟨t,.inr ⟨A,B,pair,ez,te⟩,am_of (am_exact w pair) ez tv⟩
  exact ⟨A,B,z,t,v,xi,pair,ez,te,tv,am_trans (norm_unique w zv zn) np⟩

theorem op_column_exists (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : rc_count Q e o x) :
    ∃ n, OPColumnReturn Q e i x n ∧ ∀ p, OPColumnReturn Q e i x p → SameRow Q n p := by
  obtain ⟨a,_,xx⟩ := cd_mul w hx hx
  obtain ⟨n,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have exactAt := op_column_return w hi hx xx ae
  exact ⟨n,(exactAt n).mpr am_refl,fun p => (exactAt p).mp⟩

#print axioms OPColumnReturn
#print axioms op_column_return
#print axioms op_column_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

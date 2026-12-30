import AbcQuietLower

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d h i j k n p r t u v x y z : X}

/-- The paired motion from OPColumnReturn, stated locally so the abc
    package depends only on the existing count sources. -/
def AbcColumnMotion (Q : X → X → Prop) (e i x n : X) : Prop :=
  ∃ A B z t v, IntrinsicSum Q x i z ∧ pmv_pair Q A B ∧ A e z ∧ B t e ∧
    A t v ∧ SameRow Q v n

/-- Every quarter-turn gives an output. Its gap from the unit is the
    same square for all choices, including all names of the output. -/
theorem abc_column_motion (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hx : rc_count Q e o x) (xx : am_mul Q e o x x a) :
    (∃ n, AbcColumnMotion Q e i x n) ∧
      ∀ p, AbcColumnMotion Q e i x p ↔ IntrinsicSum Q a e p := by
  obtain ⟨n,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have norm : ∀ z, IntrinsicSum Q x i z → NormAt Q e o z n :=
    fun _ xi => (norm_squares w hi (.inl hx) (.inl (count_one w))
      (am_one_right w (turn_axis w hi)) xi xx am_one_left ae).1
  obtain ⟨z,xi⟩ := (an_group w).reversible.toProbeSum.total x i
  have zn := norm z xi
  have nz : ¬ SameRow Q z o := fun zo =>
    roc_live w (count_mul w hx hx xx) ae ((norm_zero w zn).mpr zo)
  obtain ⟨t,zt,_⟩ := id zn
  obtain ⟨A,B,pair,ez,te⟩ := zt.resolve_left (fun both => nz both.1)
  obtain ⟨v,tv⟩ := pair.1.1 t
  have read : ∀ u p, IntrinsicSum Q x i u → NormAt Q e o u p → SameRow Q n p :=
    fun _ _ xu up => norm_unique w (norm _ xu) up
  have nv := read z v xi ⟨t,.inr ⟨A,B,pair,ez,te⟩,am_of (am_exact w pair) ez tv⟩
  refine ⟨⟨v,A,B,z,t,v,xi,pair,ez,te,tv,am_refl⟩,?_⟩
  intro p
  constructor
  · rintro ⟨F,G,y,s,u,xy,fg,ey,se,su,up⟩
    have nu := read y u xy ⟨s,.inr ⟨F,G,fg,ey,se⟩,am_of (am_exact w fg) ey su⟩
    exact (ag_rows w am_refl am_refl (am_trans nu up)).mp ae
  intro ap
  exact ⟨A,B,z,t,v,xi,pair,ez,te,tv,am_trans (am_rev nv) ((an_group w).single ae ap)⟩

#print axioms AbcColumnMotion
#print axioms abc_column_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

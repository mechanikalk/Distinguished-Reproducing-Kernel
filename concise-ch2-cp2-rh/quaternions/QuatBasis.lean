import RHPolarAngularParts
import RHPolarSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i a b c d x y u v n : X}

/-- The two coefficients of a scalar in the basis given by the unit
    and a quarter turn are fixed by the recovered adjoint. -/
def QuatPair (Q : X → X → Prop) (e o i a b x : X) : Prop :=
  am_star Q e o a a ∧ am_star Q e o b b ∧
    ∃ t, am_mul Q e o i b t ∧ IntrinsicSum Q a t x

theorem quat_pair_total (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (rx : Aligned Q e x) : ∃ a b, QuatPair Q e o i a b x := by
  obtain ⟨a,b,t,sa,sb,ib,at'⟩ := polar_angular_split w hi rx
  exact ⟨a,b,sa,sb,t,ib,at'⟩

theorem quat_pair_axis (w : rw_marked Q e o f M D P)
    (p : QuatPair Q e o i a b x) : Aligned Q e x := by
  obtain ⟨sa,sb,_,ib,at'⟩ := p
  exact an_sum_axis w (am_star_axis w sa) (am_closed w ib (am_star_axis w sb)) at'

theorem quat_pair_make (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (sa : am_star Q e o a a) (sb : am_star Q e o b b) :
    ∃ x, QuatPair Q e o i a b x := by
  obtain ⟨t,ib,_⟩ := am_total w (turn_axis w hi) b
  obtain ⟨x,at'⟩ := (an_group w).reversible.toProbeSum.total a t
  exact ⟨x,sa,sb,t,ib,at'⟩

/-- The trace determines the first coefficient. Cancel it, then
    cancel the invertible turn to recover the second coefficient. -/
theorem quat_pair_unique (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (p : QuatPair Q e o i a b x) (q : QuatPair Q e o i c d y)
    (xy : SameRow Q x y) : SameRow Q a c ∧ SameRow Q b d := by
  obtain ⟨z,_,xz,_⟩ := am_star_total w (quat_pair_axis w p)
  obtain ⟨s,sum⟩ := (an_group w).reversible.toProbeSum.total x z
  obtain ⟨sa,sb,t,ib,at'⟩ := p
  obtain ⟨sc,sd,h,id',ch⟩ := q
  have cx := (ag_rows w am_refl am_refl (am_rev xy)).mp ch
  have aa := polar_angular_double w hi xz sum sa sb ib at'
  have cc := polar_angular_double w hi xz sum sc sd id' cx
  have ac := ri_half_unique w aa cc am_refl
  have th := (an_group w).cancel ((ag_rows w ac am_refl am_refl).mp at') cx am_refl
  obtain ⟨j,_,ij,_⟩ := am_star_total w (turn_axis w hi)
  have ni : ¬ SameRow Q i o := fun io =>
    am_one_live w ((am_zero w (turn_star w hi ij).2).mpr (.inl io))
  exact ⟨ac,(am_cancel w ni ib id').mpr th⟩

theorem quat_pair_norm (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (p : QuatPair Q e o i a b x) (aa : am_mul Q e o a a u)
    (bb : am_mul Q e o b b v) (uv : IntrinsicSum Q u v n) : NormAt Q e o x n := by
  obtain ⟨sa,sb,t,ib,at'⟩ := p
  obtain ⟨j,rj,ij,_⟩ := am_star_total w (turn_axis w hi)
  obtain ⟨opp,inv⟩ := turn_star w hi ij
  obtain ⟨h,jb,_⟩ := am_total w rj b
  obtain ⟨y,ah⟩ := (an_group w).reversible.toProbeSum.total a h
  exact ⟨y,ro_norm_sum w sa sb aa bb uv ij opp inv ib jb at' ah⟩

#print axioms QuatPair
#print axioms quat_pair_total
#print axioms quat_pair_axis
#print axioms quat_pair_make
#print axioms quat_pair_unique
#print axioms quat_pair_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

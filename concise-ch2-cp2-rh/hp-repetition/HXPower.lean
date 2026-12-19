import HXAdvance
import HXStrip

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
variable {U H V G Y J K Z U₁ H₁ V₁ G₁ U₂ H₂ V₂ G₂ A B R S T N : X}

/-- Any walk ending at an associate of a prime power has the indicated
    trace coefficient. The shift is arbitrary on the recovered axis. -/
theorem hx_power (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) (rz : Aligned Q e z)
    (pow : rpow_at Q e o p a x) (xm : Associate Q e o i x m)
    (walk : HVWalk Q e o i z m u h v g U H V G) (coeff : IntrinsicSum Q U G t) :
    am_mul Q e o a v t := by
  have rn := (norm_pair_axis w pn).1
  suffices HXInvariant Q e o z n a u h v g U H V G from this.2.1 _ coeff
  refine rpow_induct pow (fun a x => ∀ m u h v g U H V G, Associate Q e o i x m →
      HVWalk Q e o i z m u h v g U H V G → HXInvariant Q e o z n a u h v g U H V G)
    ?_ ?_ _ _ _ _ _ _ _ _ _ xm walk
  · intro a x ao xe m u h v g U H V G xm path
    have ex := (associate_unit w).mpr (unit_move w (unit_one w hi) (am_rev xe))
    have unit := (associate_unit w).mp (associate_trans w hi ex xm)
    obtain ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := hx_start w hi path unit
    exact hx_initial w rz rn ao
  intro a c x y ax ih inc px m u h v g U H V G ym path
  obtain ⟨_,_,_,_,_,_,_,_,_,xb,prev,one,two⟩ := hx_strip w hi hp pn ax inc px ym path
  exact hx_advance w rz rn (ih _ _ _ _ _ _ _ _ _ xb prev) inc one two

#print axioms hx_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

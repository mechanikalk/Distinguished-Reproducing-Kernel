import AbcColumnContrast

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c a g d b u : X}

/-- The quotient by the measured gcd divides the residual supplied
    by the general test. Conversely, g divides a, so d dividing b
    already gives the full product divisibility. -/
theorem abc_first_residual (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (gcd : CountGCD Q e o c a g) (hd : rc_count Q e o d)
    (gd : am_mul Q e o g d c) (hb : rc_count Q e o b)
    (ab : am_mul Q e o a b u) : CountDvd Q e o c u ↔ CountDvd Q e o d b := by
  refine ⟨?_,fun db => abc_dvd_product w gcd.2.2.1 db gd ab⟩
  intro cu
  obtain ⟨h,r,_,other,_,_,_,_,hr,_,_,test,_⟩ := abc_residual_data w hc nc ha
  have gr := am_move w hr (count_gcd_unique w other gcd) am_refl am_refl
  have ng : ¬ SameRow Q g o := by
    obtain ⟨_,_,ga⟩ := gcd.2.2.1
    exact fun go => na ((am_zero w ga).mpr (.inl go))
  have dr := abc_dvd_cancel w ng gd gr (cd_self w hc) hd
  exact cd_trans w dr ((test b u hb ab).mp cu)

#print axioms abc_first_residual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

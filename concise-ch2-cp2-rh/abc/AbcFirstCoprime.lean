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
variable {e o f a b c d j l p t u v y z : X}

/-- A prime shared with the power would already meet the base. -/
theorem abc_first_power_coprime (w : rw_marked Q e o f M D P)
    (na : ¬ SameRow Q a o)
    (hc : rc_count Q e o c) (cop : CountCoprime Q e o a c)
    (cp : rpow_at Q e o c p u) : CountCoprime Q e o a u := by
  apply abc_direct_coprime w na
  intro i hi ia iu
  exact hi.2.2.1 (cop i hi.1 ia (abc_prime_of_power w hi hc cp iu))

/-- A prime shared with the product must meet one of its factors. -/
theorem abc_first_product_coprime (w : rw_marked Q e o f M D P)
    (na : ¬ SameRow Q a o)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v)
    (au : CountCoprime Q e o a u) (av : CountCoprime Q e o a v)
    (uv : am_mul Q e o u v t) : CountCoprime Q e o a t := by
  apply abc_direct_coprime w na
  intro i hi ia it
  exact hi.2.2.1 ((count_euclid w hi hu hv uv it).elim (au i hi.1 ia) (av i hi.1 ia))

/-- Read the cube first at p, then at d. The same three factors
    give the power of u at the sum d + (d + d). -/
theorem abc_first_cubic_power (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (cc : am_mul Q e o c c y) (cy : am_mul Q e o c y z)
    (cp : rpow_at Q e o c p u) (zp : rpow_at Q e o z p v)
    (dd : IntrinsicSum Q d d l) (dl : IntrinsicSum Q d l j)
    (vd : rpow_at Q e o v d b) : rpow_at Q e o u j b := by
  obtain ⟨s,yp,_,_,_⟩ := abc_power w (count_mul w hc hc cc) (aq_live w cc nc nc) (rpow_count cp)
  have uu := (rpow_product w cc cp cp).mp yp
  have us := (rpow_product w cy cp yp).mp zp
  obtain ⟨x,ud,hx,_,_⟩ := abc_power w (abc_power_count w hc cp)
    (abc_power_live w hc nc cp) (rpow_count vd)
  obtain ⟨r,_,xx⟩ := cd_mul w hx hx
  have sd := (rpow_product w uu ud ud).mpr xx
  have xr := (rpow_product w us ud sd).mp vd
  exact rpow_add w ud (rpow_add w ud ud dd xx) dl xr

#print axioms abc_first_power_coprime
#print axioms abc_first_product_coprime
#print axioms abc_first_cubic_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

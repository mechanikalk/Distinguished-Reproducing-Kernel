import AbcDirectLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b n x y z : X}

/-- Consecutive counts share only the unit. If their product is
    divisible by n, the two gcds with n recover n exactly. Scaling
    the first gcd by y and the second by a retains the full divisor. -/
theorem abc_window_split (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hy : rc_count Q e o y) (yx : IntrinsicSum Q e y x)
    (xy : am_mul Q e o x y z) (nz : CountDvd Q e o n z)
    (gx : CountGCD Q e o x n a) (gy : CountGCD Q e o y n b) :
    am_mul Q e o a b n ∧ CountCoprime Q e o a b := by
  have cop : CountCoprime Q e o a b := by
    intro i hi ia ib
    obtain ⟨j,hj,ij⟩ := cd_diff w hi (count_one w) (cd_trans w ib gy.2.1)
      (cd_trans w ia gx.2.1) (an_swap w yx)
    exact (factor_one w hi hj ij).1
  obtain ⟨u,_,ny⟩ := cd_mul w hn hy
  obtain ⟨v,_,ay⟩ := cd_mul w gx.1 hy
  have nv := gx.2.2.2 n y z u v hn hy (aq_comm w xy (cd_axis w hy))
    (aq_comm w ny (cd_axis w hy)) (aq_comm w ay (cd_axis w hy)) nz ⟨y,hy,ny⟩
  obtain ⟨r,_,na⟩ := cd_mul w hn gx.1
  obtain ⟨s,_,ab⟩ := cd_mul w gx.1 gy.1
  have ns := gy.2.2.2 n a v r s hn gx.1 ay (aq_comm w na (cd_axis w gx.1)) ab nv ⟨a,gx.1,na⟩
  have sn := crt_product_dvd w gx.1 gy.1 ab cop gx.2.2.1 gy.2.2.1
  exact ⟨am_move w ab am_refl am_refl (cd_antisymm w sn ns),cop⟩

#print axioms abc_window_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

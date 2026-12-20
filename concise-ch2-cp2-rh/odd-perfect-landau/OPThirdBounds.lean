import OPThirdOutput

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

/-- After one earlier contribution to a, the second square can
    supply at most one more a. A second q is already impossible
    without any other contributor. -/
theorem op_third_bounds (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (profile : OPShortPowers Q e o n d t q)
    (left : OPContributor Q e o n t q a)
    (source : OPSupply Q e o n p a) (pb : ¬ SameRow Q p b)
    (supply : ∀ u, CountDvd Q e o u v → OPSupply Q e o n b u) :
    (∀ z, am_mul Q e o a a z → ¬ CountDvd Q e o z v) ∧
      ∀ z, am_mul Q e o q q z → ¬ CountDvd Q e o z v := by
  constructor
  · intro z aa zv
    have ha := left.1
    have ta := profile.2.2.2.2 a ha left.2.1 left.2.2.1
    have oa : ¬ CountDvd Q e o d a := fun da => odd (cd_trans w da left.2.1)
    obtain ⟨u,_,za⟩ := cd_mul w (count_mul w ha.1 ha.1 aa) ha.1
    exact op_two_limit w two three perfect ha oa ta aa za
      (op_supply_pair w read (supply z zv) source (fun eq => pb (am_rev eq)) za)
  intro z qq zv
  have hq := profile.1
  have tq := profile.2.1
  have qn := (multiplicity_support w hq tq).mpr (am_one_live w)
  have oq : ¬ CountDvd Q e o d q := fun dq => odd (cd_trans w dq qn)
  obtain ⟨k,x,h,u,hb,tk,pow,scan,zu⟩ := supply z zv
  exact op_one_limit w two perfect hq oq tq qq (op_donor_return w read hb tk pow scan zu)

/-- Changing representatives of the square reading and of its
    quotient by three preserves that quotient by rows. -/
theorem op_third_unique (w : rw_marked Q e o f M D P)
    (nt : ¬ SameRow Q t o)
    (xe : IntrinsicSum Q b e x) (bx : am_mul Q e o b x y) (ye : IntrinsicSum Q y e z)
    (tv : am_mul Q e o t v z)
    (ie : IntrinsicSum Q b e i) (bi : am_mul Q e o b i j) (je : IntrinsicSum Q j e k)
    (tg : am_mul Q e o t g k) : SameRow Q g v := by
  have jy := am_congr w bi bx am_refl ((an_group w).single ie xe)
  have kz := (an_group w).single ((ag_rows w jy am_refl am_refl).mp je) ye
  exact (am_cancel w nt tg tv).mpr kz

#print axioms op_third_bounds
#print axioms op_third_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

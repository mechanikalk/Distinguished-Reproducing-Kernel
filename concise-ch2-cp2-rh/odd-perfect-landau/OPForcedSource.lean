import OPThirdBounds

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

/-- If the first contributor is at most thirteen and one copy
    is already supplied outside the other square, the other square
    must supply q. When it also supplies a, the residual factor is q. -/
theorem op_forced_source (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l r)
    (six : IntrinsicSum Q t t i) (twelve : IntrinsicSum Q i i j)
    (thirteen : IntrinsicSum Q j e m)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (profile : OPShortPowers Q e o n d t q)
    (left : OPContributor Q e o n t q a) (right : OPContributor Q e o n t q b)
    (ab : ¬ SameRow Q a b) (bound : Within Q e o a m)
    (source : OPSupply Q e o n p a) (pb : ¬ SameRow Q p b) :
    OPSupply Q e o n b q ∧
    ∀ x y z g u, IntrinsicSum Q b e x → am_mul Q e o b x y → IntrinsicSum Q y e z →
      am_mul Q e o t g z → am_mul Q e o a u g → rc_count Q e o u → SameRow Q u q := by
  obtain ⟨x,y,z,v,xe,bx,ye,hv,tv,miss,free,supply⟩ := op_third_output w two three read profile right
  have mv := op_large_third w two three four seven six twelve thirteen right.1 right.2.2.2
    xe bx ye hv tv
  have all := op_third_choices w two three read odd perfect profile left right ab
    xe bx ye hv tv miss free supply
  obtain ⟨once,twice⟩ := op_third_bounds w two three read odd perfect profile left source pb supply
  have ht := count_prime_three w two three
  have nv : ¬ SameRow Q v o := fun vo => miss (cd_zero w ht.1 vo)
  obtain ⟨choice,last⟩ := op_two_factors w left.1 profile.1 hv nv all once twice
  have qv := choice.resolve_left (fun va => read_no_back w mv
    (within_trans w (divisor_within w hv left.1.2.1 va) bound))
  refine ⟨supply q qv,?_⟩
  intro x' y' z' g u xe' bx' ye' tg au hu
  have gv := op_third_unique w ht.2.1 xe bx ye tv xe' bx' ye' tg
  have au' := am_move w au am_refl am_refl gv
  apply last u au' hu
  apply (count_euclid w profile.1 left.1.1 hu au' qv).resolve_left
  rintro ⟨k,hk,qk⟩
  have ke := (left.1.2.2.2 q k profile.1.1 hk qk).resolve_left profile.1.2.2.1
  exact left.2.2.1 (am_congr w qk (am_one_right w (cd_axis w profile.1.1)) am_refl ke)

#print axioms op_forced_source
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

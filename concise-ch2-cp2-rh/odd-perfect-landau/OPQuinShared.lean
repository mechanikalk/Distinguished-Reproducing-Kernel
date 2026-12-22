import OPQuinMiss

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

/-- A nonsquare factor of an odd square must share a prime with
    the complementary factor. The two divisor readings detect this. -/
theorem op_quin_shared (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (base : DivisorRead Q e o m j v)
    (om : ¬ CountDvd Q e o d m) (ov : ¬ CountDvd Q e o d v)
    (hc : rc_count Q e o c) (hr : rc_count Q e o r)
    (cr : am_mul Q e o c r m)
    (miss : ∀ y, rc_count Q e o y → am_mul Q e o y y c → False) :
    ∃ q, CountPrime Q e o q ∧ CountDvd Q e o q c ∧ CountDvd Q e o q r := by
  have nc : ¬ SameRow Q c o := fun co => base.1 ((am_zero w cr).mpr (.inl co))
  have nr : ¬ SameRow Q r o := fun ro => base.1 ((am_zero w cr).mpr (.inr ro))
  obtain ⟨g,gd⟩ := count_gcd w hc hr
  have ng : ¬ SameRow Q g o := by
    obtain ⟨x,_,gx⟩ := gd.2.1
    exact fun go => nc ((am_zero w gx).mpr (.inl go))
  have ne : ¬ SameRow Q g e := by
    intro ge
    have cop : CountCoprime Q e o c r := by
      intro a ha ac ar
      obtain ⟨x,hx,ax⟩ := count_greatest w gd ha ac ar
      exact (factor_one w ha hx (am_move w ax am_refl am_refl ge)).1
    obtain ⟨i,b,first,_,_,_⟩ := divisor_read_exists w hc nc
    obtain ⟨k,u,last,_,hu,_⟩ := divisor_read_exists w hr nr
    have bu := op_coprime_product w cop cr first last base
    have ob : ¬ CountDvd Q e o d b := fun db => ov (cd_trans w db ⟨u,hu,bu⟩)
    have oc : ¬ CountDvd Q e o d c := fun dc => om (cd_trans w dc ⟨r,hr,cr⟩)
    obtain ⟨y,hy,yy⟩ := (op_square_read w two first oc).mp ob
    exact miss y hy yy
  obtain ⟨q,hq,qg⟩ := count_prime_factor w gd.1 ng ne
  exact ⟨q,hq,cd_trans w qg gd.2.1,cd_trans w qg gd.2.2.1⟩

#print axioms op_quin_shared
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

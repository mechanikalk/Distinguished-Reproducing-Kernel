import AbcReturnPrefix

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

/-- The largest divisor of u which can divide any full return.
    The order is divisibility. No input or factorization is chosen. -/
def AbcReturnPart (Q : X → X → Prop) (e o u g : X) : Prop :=
  rc_count Q e o g ∧ CountDvd Q e o g u ∧ TurnRoot Q e o g ∧
    ∀ d, rc_count Q e o d → CountDvd Q e o d u → TurnRoot Q e o d → CountDvd Q e o d g

theorem abc_return_part_mono (w : rw_marked Q e o f M D P)
    (left : AbcReturnPart Q e o u g) (right : AbcReturnPart Q e o v t)
    (uv : CountDvd Q e o u v) : CountDvd Q e o g t :=
  right.2.2.2 g left.1 (cd_trans w left.2.1 uv) left.2.2.1

/-- The same return n computes the greatest possible overlap on every
    positive divisor of u, even when these divisors share factors. -/
theorem abc_return_parts (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o) :
    ∃ n, AbcFullReturn Q e o n ∧
      ∀ v g, rc_count Q e o v → CountDvd Q e o v u → CountGCD Q e o v n g →
        AbcReturnPart Q e o v g := by
  obtain ⟨n,ret,all⟩ := abc_return_prefix w hu
  refine ⟨n,ret,?_⟩
  intro v g _ vu gcd
  refine ⟨gcd.1,gcd.2.1,(abc_return_root w).mpr ⟨n,ret,gcd.2.2.1⟩,?_⟩
  intro d hd dv hit
  have du := cd_trans w dv vu
  have nd : ¬ SameRow Q d o := by
    obtain ⟨_,_,mul⟩ := du
    exact fun eq => nu ((am_zero w mul).mpr (.inl eq))
  exact count_greatest w gcd hd dv ((all d hd nd (divisor_within w hd nu du)).mpr hit)

theorem abc_return_part (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o) :
    ∃ g, AbcReturnPart Q e o u g ∧ (¬ SameRow Q g o) ∧
      (∀ t, AbcReturnPart Q e o u t → SameRow Q g t) ∧
      ∀ n, AbcFullReturn Q e o n → (CountDvd Q e o g n ↔ CountGCD Q e o u n g) := by
  obtain ⟨m,ret,all⟩ := abc_return_parts w hu nu
  obtain ⟨g,gcd⟩ := count_gcd w hu (abc_return_positive w ret).1
  have part := all u g hu (cd_self w hu) gcd
  have ng : ¬ SameRow Q g o := by
    obtain ⟨_,_,mul⟩ := gcd.2.1
    exact fun eq => nu ((am_zero w mul).mpr (.inl eq))
  refine ⟨g,part,ng,fun t other => cd_antisymm w
    (abc_return_part_mono w part other (cd_self w hu))
    (abc_return_part_mono w other part (cd_self w hu)),?_⟩
  intro n full
  refine ⟨?_,fun common => common.2.2.1⟩
  intro gn
  obtain ⟨t,common⟩ := count_gcd w hu (abc_return_positive w full).1
  have tg := part.2.2.2 t common.1 common.2.1 ((abc_return_root w).mpr ⟨n,full,common.2.2.1⟩)
  have eq := cd_antisymm w (count_greatest w common part.1 part.2.1 gn) tg
  refine ⟨part.1,part.2.1,gn,?_⟩
  intro d k x y z hd hk ku kn kg
  exact common.2.2.2 d k x y z hd hk ku kn (am_move w kg am_refl eq am_refl)

#print axioms AbcReturnPart
#print axioms abc_return_part_mono
#print axioms abc_return_parts
#print axioms abc_return_part
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

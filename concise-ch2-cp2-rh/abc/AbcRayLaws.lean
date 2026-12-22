import AbcRayNine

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

/-- Only the primes with the unit residue at the chosen power
    of two enter the two tests. Neither requires bounding the
    remaining part of the least input. -/
def AbcRayLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ j Y x p, rc_count Q e o j → rc_count Q e o Y → AbcFirstInput Q e o j Y x →
    CountPrime Q e o p → (CountDvd Q e o p x ↔
      ∃ c, rc_count Q e o c ∧ Within Q e o c Y ∧ AbcEarlyHeight Q e o j c ∧ CountDvd Q e o p c)) ∧
  (∀ j Y x p, rc_count Q e o j → rc_count Q e o Y → AbcFirstInput Q e o j Y x →
    CountPrime Q e o p → CountDvd Q e o p x → AbcRayBirth Q e o j Y p) ∧
  (∀ j V Y x b, rc_count Q e o j → rc_count Q e o V → rc_count Q e o Y → Within Q e o Y V →
    AbcFirstInput Q e o j Y x → rc_count Q e o b → CountDvd Q e o b x →
    (∀ p, CountPrime Q e o p → CountDvd Q e o p b → CongruentCount Q e o V p e) →
    SameRow Q b e) ∧
  AbcRayForce Q e o ∧ AbcRayNine Q e o ∧
  (AbcUniform Q e o ↔ AbcRayStop Q e o) ∧ (AbcUniform Q e o ↔ AbcRaySmall Q e o)

theorem abc_ray_laws (w : rw_marked Q e o f M D P) : AbcRayLaws Q e o :=
  ⟨fun _ _ _ _ => abc_ray_support w,fun _ _ _ _ => abc_ray_birth w,
    fun _ _ _ _ _ => abc_ray_prefix w,abc_ray_force w,abc_ray_nine w,
    ⟨abc_ray_stop w,fun stop => abc_ray_uniform w (abc_ray_small w stop)⟩,
    ⟨fun all => abc_ray_small w (abc_ray_stop w all),abc_ray_uniform w⟩⟩

#print axioms AbcRayLaws
#print axioms abc_ray_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

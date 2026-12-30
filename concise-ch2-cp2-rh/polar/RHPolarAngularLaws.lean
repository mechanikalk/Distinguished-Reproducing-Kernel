import RHPolarAngularLinear

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {h g A B C U V T : X}


/-- The angular tangent at the marked unit is equivalent, up to rows,
    to three independent fixed scalars. Both directions preserve sums
    and fixed-scalar multiplication. The description works for every
    quarter turn in this same frame. -/
def PolarAngularLaws (Q : X → X → Prop) (e o f : X) :=
  ∀ i, Turn Q e o i →
    ap_value Q e o e e e ∧
    (∀ a, PolarAngularTangent Q e o a ↔ ∃ u v t, PolarAngularAt Q e o f i a u v t) ∧
    (∀ u v t, am_star Q e o u u → am_star Q e o v v → am_star Q e o t t →
      ∃ a, PolarAngularTangent Q e o a ∧ PolarAngularAt Q e o f i a u v t) ∧
    (∀ a u v t b x y z, PolarAngularAt Q e o f i a u v t → PolarAngularAt Q e o f i b x y z →
      (SameRow Q a b ↔ u = x ∧ v = y ∧ t = z)) ∧
    (∀ a u v t r b x y z, PolarAngularAt Q e o f i a u v t → am_star Q e o r r →
      am_mul Q e o r a b → am_mul Q e o r u x → am_mul Q e o r v y → am_mul Q e o r t z →
      PolarAngularAt Q e o f i b x y z) ∧
    (∀ a u v t b x y z r, PolarAngularAt Q e o f i a u v t → PolarAngularAt Q e o f i b x y z →
      am_star Q e o r r → (am_mul Q e o r a b ↔
        am_mul Q e o r u x ∧ am_mul Q e o r v y ∧ am_mul Q e o r t z)) ∧
    (∀ a u v t b x y z c U V T, PolarAngularAt Q e o f i a u v t → PolarAngularAt Q e o f i b x y z →
      IntrinsicSum Q a b c → IntrinsicSum Q u x U → IntrinsicSum Q v y V → IntrinsicSum Q t z T →
      PolarAngularAt Q e o f i c U V T) ∧
    (∀ a u v t b x y z c U V T, PolarAngularAt Q e o f i a u v t → PolarAngularAt Q e o f i b x y z →
      PolarAngularAt Q e o f i c U V T → (IntrinsicSum Q a b c ↔
        IntrinsicSum Q u x U ∧ IntrinsicSum Q v y V ∧ IntrinsicSum Q t z T))

theorem polar_angular_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    PolarAngularLaws Q e o f := by
  unfold PolarAngularLaws
  intro i hi
  exact ⟨ap_scalar w am_unit,fun _ => polar_angular_tangent w hi,
    fun _ _ _ => polar_angular_exist w hi,
    fun _ _ _ _ _ _ _ _ => polar_angular_same w pin hi,
    fun _ _ _ _ _ _ _ _ _ => polar_angular_scale w,
    fun _ _ _ _ _ _ _ _ _ => polar_angular_scale_iff w pin hi,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => polar_angular_add w,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => polar_angular_add_iff w pin hi⟩

#print axioms PolarAngularLaws
#print axioms polar_angular_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

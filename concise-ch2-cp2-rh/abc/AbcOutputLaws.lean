import AbcOutputSparse
import AbcOutputRoot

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

/-- The count with the output factor bounded is unconditional.
    The stronger count at each individual output factor and the
    bound on that factor itself are equivalent to ordinary abc. -/
def AbcOutputLaws (Q : X → X → Prop) (e o : X) : Prop :=
  (AbcUniform Q e o ↔ AbcOutputTail Q e o) ∧
  (AbcUniform Q e o ↔ AbcOutputRoot Q e o) ∧
  (∀ a b c n r z j t k l u v h, AbcPoint Q e o a b c n r → AbcRepeatLeg Q e o c z →
    rc_count Q e o j → (¬ SameRow Q j o) → am_mul Q e o j r t → IntrinsicSum Q k e l →
    rpow_at Q e o t l u → rpow_at Q e o c k v → rpow_at Q e o z l h →
    (∃ A B E T R x y g, AbcRadical Q e o a A ∧ AbcRadical Q e o b B ∧
      AbcRadical Q e o c E ∧ am_mul Q e o E z c ∧ am_mul Q e o A B T ∧
      am_mul Q e o T E r ∧ am_mul Q e o j T R ∧ rpow_at Q e o R l x ∧
      rpow_at Q e o z k y ∧ am_mul Q e o x E g ∧
      (Smaller Q e o u v ↔ Smaller Q e o g y)) ∧
    (Smaller Q e o u v → Smaller Q e o c h)) ∧
  ∃ d, IntrinsicSum Q e e d ∧ ∀ k, rc_count Q e o k →
    ∃ l, IntrinsicSum Q k e l ∧ AbcOutputSparse Q e o k l ∧
      ∀ D', rc_count Q e o D' → Within Q e o d D' →
        ∃ m p v V, am_mul Q e o l D' m ∧ am_mul Q e o k D' p ∧
          IntrinsicSum Q p d v ∧ IntrinsicSum Q v e V ∧ AbcOutputCount Q e o k l m V

theorem abc_output_laws (w : rw_marked Q e o f M D P) : AbcOutputLaws Q e o := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  refine ⟨abc_output_tail w,abc_output_root w,fun _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    abc_output_height w,d,two,?_⟩
  intro k hk
  obtain ⟨l,kl⟩ := plus k e
  exact ⟨l,kl,abc_output_sparse w hk kl two,fun _ => abc_output_scales w hk kl two⟩

#print axioms AbcOutputLaws
#print axioms abc_output_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

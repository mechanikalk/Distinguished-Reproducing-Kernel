import RHCoreZero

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

variable {S : X → Prop} {K L : X → X → X → Prop} {g h : X}
variable {H : X → X → Prop}

/-- The chosen commuting update gives a single reading at every
    nonzero image. All shifts are allowed, including t = 0. -/
def CoreLaws (Q : X → X → Prop) (e o i : X) (S : X → Prop)
    (K L : X → X → X → Prop) : Prop :=
  (∀ t x, Aligned Q e t → S x → (¬ SameRow Q x o) →
    (∃ u, ∀ y, SameImage Q e S y x → ∀ v, CoreReading Q e o S K L t y v ↔ v=u) ∧
    ∀ u, CoreReading Q e o S K L t x u ↔ ∃ A, CorePath Q e o i t x A ∧ CoreValue Q A u) ∧
  (∀ t p n A u, Aligned Q e t → PrimeEquation Q e o i p → NormAt Q e o p n →
    CorePath Q e o i t p A → CoreValue Q A u → IntrinsicSum Q t n u) ∧
  (∀ t z x A u, Aligned Q e t → IntrinsicSum Q z e t →
    CorePath Q e o i t x A → CoreValue Q A u → (¬ LatticeUnit Q e o i x) →
    ∃ m r s, NormAt Q e o x m ∧ am_mul Q e o t u r ∧ am_mul Q e o z A.1.1 s ∧
      ∃ a, IntrinsicSum Q s A.2.2 a ∧ IntrinsicSum Q a m r) ∧
  (∀ x A u, CorePath Q e o i e x A → CoreValue Q A u → (¬ LatticeUnit Q e o i x) →
    ∃ m, NormAt Q e o x m ∧ IntrinsicSum Q m e u) ∧
  ∀ t p n x b A u B r, Aligned Q e t → PrimeEquation Q e o i p → NormAt Q e o p n →
    am_mul Q e o p x b → (¬ LatticeUnit Q e o i x) →
    CorePath Q e o i t x A → CoreValue Q A u → CorePath Q e o i t b B → CoreValue Q B r →
    ∃ m d, NormAt Q e o x m ∧ am_mul Q e o n A.2.1 d ∧
      ∃ a b', IntrinsicSum Q t n a ∧ am_mul Q e o a u b' ∧
        ∃ c, IntrinsicSum Q r d c ∧ IntrinsicSum Q c m b'

theorem core_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (motion : RootMotion Q e H)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    CoreLaws Q e o i (Walk M H o) K L := by
  have eq := (number_layers w pin hi motion).2.2.1
  refine ⟨?_,fun _ _ _ _ _ => core_prime w pin hi,fun _ _ _ _ _ => core_channels w hi,
    fun _ _ _ => core_zero w pin hi,fun _ _ _ _ _ _ _ _ _ => core_divisor w pin hi⟩
  intro t x rt sx nx
  have hx := (eq x).mp sx
  exact ⟨core_reading w pin hi eq k' l' rt hx nx,
    fun _ => core_reading_iff w pin hi eq k' l' hx nx⟩

#print axioms core_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

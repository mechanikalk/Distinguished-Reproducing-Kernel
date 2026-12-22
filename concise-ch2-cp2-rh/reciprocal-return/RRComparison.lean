import RRDirect

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

/-- Recover the positive input from the compact diagonal and compare
    the selected graph with its weights at that same entry. -/
def RRComparison (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) : Prop :=
  ∀ n, ro_positive Q e o n → (∃ c, K n n c) ∧ ∀ c, K n n c →
    (∃ d a, am_mul Q e o n n d ∧ IntrinsicSum Q e d a ∧
      am_star Q e o a a ∧ hs_cube Q e o a c) ∧
    (∀ m r, ro_positive Q e o m → K m m r → SameRow Q c r → SameRow Q n m) ∧
    ∀ k j t, RRWeight Q e o n k j t ↔ CutWeight Q e o K k j c t

theorem rr_comparison (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) : RRComparison Q e o K := by
  intro n pn
  obtain ⟨c,cc,_⟩ := (ac_total w n n).1
  refine ⟨⟨c,(kc n n c).mpr cc⟩,?_⟩
  intro d rd
  exact ⟨cut_read w kc pn rd,fun _ _ pm rm => cut_injective w kc pn pm rd rm,
    fun _ _ _ => rr_weight_read w kc pn rd⟩

#print axioms RRComparison
#print axioms rr_comparison

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

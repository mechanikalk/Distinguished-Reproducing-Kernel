import Arithmetic

run_cmd ProofLoader.load "Recording"

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- Apply the recording rule to the whole proved statement, including
    any implications, then verify its endpoint on both tables. -/
theorem hs_exact_register (Z : Prop) (proof : Z) :
    ∀ (Y : Type) (G : Y → Y → Prop) (E : Y) (U V : Y → Y → Y → Prop),
      rax_solution G E U V → ∀ T, pure_chain U V Z T → VerifiedBit U T ∧ VerifiedBit V T := by
  intro Y G E U V s T chain
  have h := rax_register Z proof Y G E U V s T chain
  have v := hs_exact_verified s T
  exact ⟨v.1.mpr h,v.2.mpr h⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {sign : Bool}

/-- A later record on either face is verified precisely when the
    original proposition holds, including when it was an implication. -/
theorem hs_exact_readback (s : rax_solution Q e K L) (Z T : Prop) (c : pure_chain K L Z T) :
    (VerifiedBit K T ↔ Z) ∧ (VerifiedBit L T ↔ Z) := by
  have back := au_chain_iff (rax_solution_iff.mp s) c
  have v := hs_exact_verified s T
  exact ⟨v.1.trans back,v.2.trans back⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

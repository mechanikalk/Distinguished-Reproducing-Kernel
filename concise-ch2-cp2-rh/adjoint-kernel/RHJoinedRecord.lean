import RHJointReturn
import RHCutSplit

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
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- The actual reader belongs to the proof library. Specialize a
    universal record to an earlier, independently constructed example. -/
theorem joined_readback (Z : Prop) (book : ∀ (Y : Type) (R : Y → Y → Prop) (i : Y) (A B : Y → Y → Y → Prop),
      rax_solution R i A B → hs_member A B Z) : Z := by
  obtain ⟨X,Q,e,K,L,_,pair,_⟩ := joint_model
  exact hs_member_read (book X Q e K L pair)

/-- Record the two directions of the universal recording rule itself. -/
theorem joined_rules (sol : rax_solution Q e K L) :
    hs_member K L (∀ Z : Prop, Z ↔ ∀ (Y : Type) (R : Y → Y → Prop) (i : Y) (A B : Y → Y → Y → Prop),
      rax_solution R i A B → hs_member A B Z) :=
  (hs_member_rule sol _).mp (fun Z => ⟨hs_member_write Z,joined_readback Z⟩)

/-- The cut branch is a separate consequence of the same selected
    solution. Its statements are recorded without using the line test. -/
theorem joined_cuts (sol : rax_solution Q e K L) :
    hs_member K L (∃ o, Origin Q o ∧ ∀ k j, rc_count Q e o k → rc_count Q e o j →
      (∃ A B, LocatedCut Q e o A B ∧
        (∀ n s h, CutInterval Q e o K k j n s h → A s ∧ B h) ∧
        ∀ U V, LocatedCut Q e o U V →
          (∀ n s h, CutInterval Q e o K k j n s h → U s ∧ V h) →
          (∀ x, A x ↔ U x) ∧ (∀ y, B y ↔ V y)) ∧
      (∀ x c a b t, ro_positive Q e o x → K x x c →
        IntrinsicSum Q k e a → IntrinsicSum Q a e b → CutWeight Q e o K k o c t →
        ∃ y, rpow_at Q e o x b y ∧ am_mul Q e o y t e) ∧
      ∀ k' j' n s, IntrinsicSum Q k e k' → IntrinsicSum Q j e j' → CutSum Q e o K k j n s →
        ∃ x y, CutSum Q e o K k' j n x ∧ CutSum Q e o K k j' n y ∧ IntrinsicSum Q x y s) := by
  apply (hs_member_rule sol _).mp
  obtain ⟨o,_,_,_,_,w,kval,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,ra_origin w,?_⟩
  intro k j ck cj
  obtain ⟨A,B,cut,bounds⟩ := cut_exists w kval ck cj
  exact ⟨⟨A,B,cut,bounds,fun _ _ => cut_unique_value w kval ck cj cut bounds⟩,
    fun _ _ _ _ _ => cut_dirichlet w kval,fun _ _ _ _ => cut_split_sum w⟩

#print axioms joined_readback
#print axioms joined_rules
#print axioms joined_cuts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import RHJoinedScalar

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

/-- All three Hermitian statements and the reflected distance are
    outputs of selection. Each observation is unique up to row equality. -/
def HermitianReadings (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) : Prop :=
  ∃ o t n h, Origin Q o ∧ IntrinsicSum Q e e t ∧ IntrinsicSum Q t e n ∧ IntrinsicSum Q n n h ∧
    (∀ x y a b, K x y a → K y x b → am_star Q e o a b) ∧
    (∀ x y a b, L x y a → L y x b → am_star Q e o a b) ∧
    (∀ x y, ∃ a, EvenCell Q e o K L x y a ∧ ∀ b, EvenCell Q e o K L x y b → SameRow Q a b) ∧
    (∀ x y a b, EvenCell Q e o K L x y a → EvenCell Q e o K L y x b → am_star Q e o a b) ∧
    (∀ x a, EvenCell Q e o K L x x a → am_star Q e o a a) ∧
    ∀ x, Aligned Q e x →
      ∃ a y H J W m p b q r, am_star Q e o x a ∧ IntrinsicSum Q a y e ∧
      IntrinsicSum Q y H x ∧ IntrinsicSum Q a J x ∧ IntrinsicSum Q e J W ∧
      am_star Q e o H H ∧ (∃ j, am_star Q e o J j ∧ IntrinsicSum Q J j o) ∧
      (∀ x y u v a, am_mul Q e o H x y → am_mul Q e o H u v →
        (ap_value Q e o y u a ↔ ap_value Q e o x v a)) ∧
      (∀ x y u v t a, am_mul Q e o J x y → am_mul Q e o J u v → IntrinsicSum Q v t o →
        (ap_value Q e o y u a ↔ ap_value Q e o x t a)) ∧
      NormAt Q e o H m ∧ NormAt Q e o J p ∧ IntrinsicSum Q e p b ∧ NormAt Q e o W b ∧
      am_mul Q e o m b q ∧ am_mul Q e o h q r ∧ ro_real_square Q e o r ∧ am_star Q e o r r ∧
      (SameRow Q r o ↔ Critical Q e o x) ∧
      (∀ a b c g, EvenCell Q e o K L x x a → EvenCell Q e o K L y y b →
          EvenCell Q e o K L x y c → EvenCell Q e o K L y x g →
          ∃ i j, IntrinsicSum Q a b i ∧ IntrinsicSum Q g c j ∧ IntrinsicSum Q j r i ∧
            (SameRow Q j i ↔ Critical Q e o x)) ∧
      ((∀ u v, EvenCell Q e o K L x u v ↔ EvenCell Q e o K L y u v) ↔ Critical Q e o x)

theorem joined_solution (sol : rax_solution Q e K L) : HermitianReadings Q e K L := by
  obtain ⟨o,_,_,_,_,w,kval,lval⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,two⟩ := add e e
  obtain ⟨n,three⟩ := add t e
  obtain ⟨h,six⟩ := add n n
  obtain ⟨left,right⟩ := joined_faces w kval lval
  refine ⟨o,t,n,h,ra_origin w,two,three,six,left,right,?_,
    fun _ _ _ _ => joined_adjoint w kval lval,
    fun _ _ a => joined_adjoint w kval lval a a,
    fun _ => joined_scalar w kval lval two three six⟩
  intro x y
  obtain ⟨a,read⟩ := joined_total w kval lval x y
  exact ⟨a,read,fun _ => joined_unique w kval lval read⟩

#print axioms HermitianReadings
#print axioms joined_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

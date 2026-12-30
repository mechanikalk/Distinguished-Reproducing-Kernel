import RHPowersCounts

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

/-- These are conclusions on an already recovered pair of graphs.
    No part of this declaration occurs in the return input. -/
def PowerConclusions (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop) : Prop :=
  ∃ o, Origin Q o ∧ (∃ i, Turn Q e o i) ∧ ∀ i, Turn Q e o i →
    let S := Gaussian Q e o i
    (∀ p n, PrimeEquation Q e o i p → NormAt Q e o p n →
      (∀ z k, Aligned Q e z → rc_count Q e o k →
        ∃ j t α β A B q h, IntrinsicSum Q n z j ∧ IntrinsicSum Q j e t ∧
          IntrinsicSum Q α β t ∧ am_mul Q e o α β n ∧
          rpow_at Q e o α k A ∧ rpow_at Q e o β k B ∧ IntrinsicSum Q A B h ∧
          rpow_at Q e o p k q ∧ PathTrace Q e o S K L z q h ∧
          ∀ c d U V, IntrinsicSum Q c d t → am_mul Q e o c d n →
            rpow_at Q e o c k U → rpow_at Q e o d k V → IntrinsicSum Q U V h) ∧
      ∀ s, PrimeBand Q e o n s → Critical Q e o s) ∧
    (∀ t j, IntrinsicSum Q e e t → rc_count Q e o j →
      ∃ k, rc_count Q e o k ∧ rpow_at Q e o t j k ∧
        ∀ p n s, PrimeEquation Q e o i p → NormAt Q e o p n → PrimeBand Q e o n s →
          PowerApproximation Q e o S K L p n k s) ∧
    (∀ t j, IntrinsicSum Q e e t → rc_count Q e o j →
      ∃ l k, IntrinsicSum Q j j l ∧ rc_count Q e o k ∧ rpow_at Q e o t l k ∧
        ∀ p n s, PrimeEquation Q e o i p → NormAt Q e o p n → PrimeBand Q e o n s →
        ∃ r c z q h H m A, PrimeBand Q e o n r ∧ Critical Q e o r ∧
          Casimir Q e o r c ∧ IntrinsicSum Q c e z ∧ rpow_at Q e o p k q ∧
          PathTrace Q e o S K L z q o ∧ RadialGram Q e o true s r h ∧
          IntrinsicSum Q h h H ∧ IntrinsicSum Q H H m ∧
          am_mul Q e o j m A ∧ ro_less Q e o A e ∧
          ∀ a B y, am_mul Q e o j a B → ro_real_square Q e o y →
            IntrinsicSum Q e y B → ro_less Q e o m a) ∧
    ∃ p μ α β γ, IntrinsicSum Q e i p ∧ PrimeEquation Q e o i p ∧
      NormAt Q e o p μ ∧ RadiusScale Q e o α β γ μ ∧
      ∃ s a d c z j t, IntrinsicSum Q s a e ∧ IntrinsicSum Q a d s ∧
        am_mul Q e o i α d ∧ NormAt Q e o d γ ∧ Casimir Q e o s c ∧
        IntrinsicSum Q c e z ∧ IntrinsicSum Q z γ o ∧ IntrinsicSum Q μ z j ∧
        IntrinsicSum Q j e t ∧ IntrinsicSum Q β β t ∧ PrimeBand Q e o μ s ∧
        Critical Q e o s ∧
        ∀ c' z' x h, Casimir Q e o s c' → IntrinsicSum Q c' e z' →
          PathTrace Q e o S K L z' x h → ¬ SameRow Q h o

/-- The pair supplies the repeated traces, the uniform estimates and
    the norm-two endpoint without a preferred choice of turn. -/
theorem powers_solution (sol : rax_solution Q e K L) : PowerConclusions Q e K L := by
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  refine ⟨o,ra_origin w,turn_exists w,?_⟩
  intro i hi S
  have eq : ∀ x, S x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  refine ⟨?_,fun _ _ => powers_family w hi eq k' l',fun _ _ => powers_counts w hi eq k' l',?_⟩
  · intro p n hp pn
    obtain ⟨ne,b,pb,bb⟩ := powers_norm w hi hp pn
    exact ⟨fun _ _ => powers_repeat w hi eq k' l' hp pn,fun _ => powers_on_line w ne pb bb⟩
  obtain ⟨p,n,ei,two,⟨a,pa,prod⟩,atom⟩ := first_atom w hi
  obtain ⟨α,β,γ,μ,scale⟩ := radius_scale w
  have pn : NormAt Q e o p μ := ⟨a,pa,am_move w prod am_refl am_refl ((an_group w).single two scale.1)⟩
  exact ⟨p,μ,α,β,γ,ei,(prime_iff_atom w hi).mpr atom,pn,scale,powers_edge w hi eq k' l' scale⟩

#print axioms PowerConclusions
#print axioms powers_solution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

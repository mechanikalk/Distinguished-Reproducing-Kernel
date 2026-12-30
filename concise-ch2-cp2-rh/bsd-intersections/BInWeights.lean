import BInInsert
import BInJump
import BInPowers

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Read the last weights from ordinary signed double totals. A
    pure prime power contributes once. A fresh prime multiplies by
    the next order, with the same rule available at the new product. -/
def BInWeights (Q : X → X → Prop) (e o i : X) (G : X → X → Prop) : Prop :=
  (∀ p, CountPrime Q e o p → ∃ m, rpow_at Q e o p i m ∧ BInLast Q e o G m e) ∧
  (∀ m x, rc_count Q e o m → ¬ SameRow Q m o → ¬ SameRow Q m e → G m x →
    BInJump Q e o G m x ∧ ∀ y, BInJump Q e o G m y ↔ SameRow Q x y) ∧
  ∀ m x p n j y, rc_count Q e o m → BInLast Q e o G m x → CountPrime Q e o p →
    ¬ CountDvd Q e o p m → am_mul Q e o p m n → IntrinsicSum Q i e j → am_mul Q e o j x y →
      BInLast Q e o (BInPass Q e o G) n y ∧ BInJump Q e o (BInPass Q e o G) n y

theorem bin_weights (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (unit : F e e) (fac : BBFactors Q e o F)
    (path : BInStack Q e o F i G) : BInWeights Q e o i G := by
  have src := (bin_layer w data path).2
  refine ⟨fun _ hp => bin_powers w data unit hp path,fun _ _ hm nm ne mx =>
    ⟨bin_jump w src hm nm ne mx,fun _ => bin_jump_iff w src hm nm ne mx⟩,?_⟩
  intro m x p n j y hm last hp pm pn ij jx
  have hn := count_mul w hp.1 hm pn
  have nn := aq_live w pn hp.2.1 (fun mo => pm (cd_zero w hp.1 mo))
  have ne := fun ne => hp.2.2.1 (factor_one w hp.1 hm (am_move w pn am_refl am_refl ne)).1
  have top := bin_insert w data fac path ij hp hm pm pn last jx
  obtain ⟨v,nv⟩ := (bin_data w src).1 n hn nn
  exact ⟨top,(bin_jump_iff w (bin_data w src) hn nn ne nv).mpr (top.1 v nv)⟩

#print axioms BInWeights
#print axioms bin_weights
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BSqLate
import BSqJoint
import BSqReturnGrid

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- For each retained prime one square resolves all the boxes
    that fit the prime. The threshold may depend on the prime.
    The original question uses k = j in the last equivalence. -/
def BSqResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BGbResult Q e o K L ∧
  ∃ m a, BGbEight Q e m ∧ IntrinsicSum Q e e a ∧ CountPrime Q e o a ∧
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
  ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → ∀ j, IntrinsicSum Q i e j →
    (∀ p v u s, CountPrime Q e o p → ¬ CountDvd Q e o p h → rpow_at Q e o p j v →
      rc_count Q e o u → rc_count Q e o s →
      (∀ n, rc_count Q e o n → Within Q e o s n →
        BSqCheck Q e o m v u n (BODiv Q e o (BFsKeep Q o (fun x => ¬ BFsInside Q e o p x) G))) →
      ∀ c d t z, IntrinsicSum Q s e c → IntrinsicSum Q c e d → IntrinsicSum Q d d t →
        am_mul Q e o d t z → Within Q e o v z) ∧
    (∀ s t, rc_count Q e o s → rc_count Q e o t →
        ∃ p v, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ Smaller Q e o t p ∧
          rpow_at Q e o p j v ∧ ∀ u, rc_count Q e o u →
            ¬ (∀ n, rc_count Q e o n → Within Q e o s n →
              BSqCheck Q e o m v u n (BODiv Q e o (BFsKeep Q o (fun x => ¬ BFsInside Q e o p x) G)))) ∧
    (BOFades Q e o (BUCoeff Q e o A B h) j ↔
      ∀ p g q v, CountPrime Q e o p → ¬ CountDvd Q e o p h →
        rc_count Q e o g → IntrinsicSum Q g e p → rpow_at Q e o g i q → rpow_at Q e o p j v →
        ∃ b, rc_count Q e o b ∧ ∀ x n, rc_count Q e o x → ¬ SameRow Q x o →
          Within Q e o b x → am_mul Q e o x x n → BSqFace Q e o A B m q v p n G) ∧
    (∀ l, Within Q e o j l → BOFades Q e o (BUCoeff Q e o A B h) l →
      ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h →
        (∀ g q v, rc_count Q e o g → IntrinsicSum Q g e p →
          rpow_at Q e o g i q → rpow_at Q e o p j v →
          ∀ c, rc_count Q e o c → ∃ x n, rc_count Q e o x ∧ ¬ SameRow Q x o ∧
            Within Q e o c x ∧ am_mul Q e o x x n ∧ BSqFace Q e o A B m q v p n G) ∧
        (∀ k, rc_count Q e o k → BSqTrials Q e o A B i j m k p G → BUIndependent Q e o A B k)) ∧
    ∀ k, rc_count Q e o k →
      ((∀ t, rc_count Q e o t → ∃ p, CountPrime Q e o p ∧ Smaller Q e o t p ∧
          ¬ CountDvd Q e o p h ∧ BSqTrials Q e o A B i j m k p G) ↔
          BUIndependent Q e o A B k ∧ BOFades Q e o (BUCoeff Q e o A B h) j)

theorem bsq_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BSqResult Q e o K L := by
  have old := bgb_result w sol ee kc lc
  obtain ⟨m,a,eight,two,prime,_⟩ := old.2
  refine ⟨old,m,a,eight,two,prime,?_⟩
  intro A B h hA hB mask nh i G path j ij
  refine ⟨fun _ _ _ _ hp ph pv hu hs => bsq_cutoff w hA hB mask path eight two prime hp ph pv hu hs,
    bsq_late w hA hB mask nh path ij eight two prime,
    bsq_exact w hA hB mask nh path ij eight,?_,
    fun _ => bsq_joint w hA hB mask nh path ij eight⟩
  intro l jl fade p hp ph
  exact ⟨fun _ _ _ => bsq_recur w hA hB mask nh path ij eight jl fade hp ph,
    fun _ hk => bsq_rank w hA hB mask nh path ij eight hk jl fade hp ph⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bsq_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BSqResult Q e o K L ∧ hs_member K L (BSqResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bsq_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BSqResult
#print axioms bsq_result
#print axioms bsq_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

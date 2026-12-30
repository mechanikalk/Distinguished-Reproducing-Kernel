import BQtPair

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

/-- The grid and growth statements concern the same coefficient.
    Supply of a free insertion remains a separate question. -/
def BQtResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BJtResult Q e o K L ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ i H, BORepeat Q e o (BUCoeff Q e o A B h) i H → BQtAccuracy Q e o H) ∧
    ∀ q i j, IntrinsicSum Q e e q → rc_count Q e o i → IntrinsicSum Q i e j →
      (∀ C F x y, BVPick Q e o A B i C F → BUPoint Q e o A B x y →
        BUFree Q e o A B C x → BQtPair Q e o A B h q i j C F x y) ∧
      (BUIndependent Q e o A B j →
        ∃ C F x y, BVPick Q e o A B i C F ∧ BUPoint Q e o A B x y ∧
          BUFree Q e o A B C x ∧ BQtPair Q e o A B h q i j C F x y)

theorem bqt_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BQtResult Q e o K L := by
  refine ⟨bjt_result w sol ee kc lc,?_⟩
  intro A B hA hB h mask nh
  refine ⟨fun _ _ path => bqt_accuracy w hA hB mask nh path,?_⟩
  intro q i j two hi ij
  refine ⟨fun _ _ _ _ first pt free => bqt_pair w hA hB mask nh two ij first pt free,?_⟩
  intro next
  obtain ⟨C,x,chain,live,interval⟩ := (bu_advance w hi ij).mp next
  have free := (bu_interval w (bu_closed w chain).2 live).mpr interval
  obtain ⟨y,pt⟩ := live
  obtain ⟨F,first⟩ := bv_pick chain
  exact ⟨C,F,x,y,first,pt,free,bqt_pair w hA hB mask nh two ij first pt free⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bqt_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BQtResult Q e o K L ∧ hs_member K L (BQtResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bqt_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BQtResult
#print axioms bqt_result
#print axioms bqt_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

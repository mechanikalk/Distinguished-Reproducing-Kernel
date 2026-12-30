import BViRead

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

/-- The two outputs at every positive count exist and use one view.
    The rank question is retained with its original coefficients and
    depth, with the growth comparison read at these outputs. -/
def BViResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BWnResult Q e o K L ∧
  (∀ r, rc_count Q e o r → ¬ SameRow Q r o →
    ∃ T n z, SameViews Q T ∧ (∀ a, T e a ↔ Q r a) ∧
      (∀ U, SameViews Q U → (∀ a, U e a ↔ Q r a) → ∀ x y, T x y ↔ U x y) ∧
      RRReads Q e n T ∧ RRReads Q e z (ReadThrough Q T T) ∧
      rc_count Q e o n ∧ rc_count Q e o z) ∧
  (∀ r T, SameViews Q T → (∀ a, T e a ↔ Q r a) →
    (∀ x y, (∀ a, T x a ↔ Q y a) ↔ am_mul Q e o r x y) ∧
    ∀ n z, (RRReads Q e n T ∧ RRReads Q e z (ReadThrough Q T T)) ↔
      (am_mul Q e o r r n ∧ am_mul Q e o n n z)) ∧
  (∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BViRead Q e o G)) ∧
  (BUBSD Q e o ↔ ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (BUIndependent Q e o A B i ↔ BViRead Q e o G))

theorem bvi_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BViResult Q e o K L := by
  have base := bwn_result w kc lc
  refine ⟨base,?_,fun _ _ t first => ⟨fun _ _ => bvi_action w sol ee t first,
    fun _ _ => bvi_twice w sol ee t first⟩,?_,?_⟩
  · intro r hr nr
    obtain ⟨T,t,first,unique⟩ := bvi_view w sol ee hr nr
    obtain ⟨n,hn,rr⟩ := cd_mul w hr hr
    obtain ⟨z,hz,nn⟩ := cd_mul w hn hn
    obtain ⟨read,bound⟩ := (bvi_twice w sol ee t first).mpr ⟨rr,nn⟩
    exact ⟨T,n,z,t,first,unique,read,bound,hn,hz⟩
  · intro A B hA hB h mask nh i G path
    exact ((base.2 A B hA hB h mask nh).1 i G path).2.2.1.trans (bvi_read w sol ee).symm
  constructor
  · intro claim A B hA hB h mask nh i G path
    exact ((base.2 A B hA hB h mask nh).2.mp (claim A B hA hB h mask nh)
      i G path).trans (bvi_read w sol ee).symm
  intro joint A B hA hB h mask nh
  exact (base.2 A B hA hB h mask nh).2.mpr (fun i G path =>
    (joint A B hA hB h mask nh i G path).trans (bvi_read w sol ee))

/-- The locked input. Record the result only after constructing it. -/
theorem bvi_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BViResult Q e o K L ∧ hs_member K L (BViResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bvi_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BViResult
#print axioms bvi_result
#print axioms bvi_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

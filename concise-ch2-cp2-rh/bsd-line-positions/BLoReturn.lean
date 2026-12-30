import BLoEscape
import BFrReturn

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
variable {E₀ : X → Prop}


/-- The original chain forces lines on a common grid. Their signed
    tests at one endpoint all compare the same two totals. -/
def BLoResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BFrResult Q e o K L ∧
  (∀ r, rc_count Q e o r → ∃ s, rc_count Q e o s ∧ BLoRoom Q e o r s) ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ k, BUIndependent Q e o A B k ↔
      ∃ C, BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧ BLoChain Q e o A B h p k C)) ∧
    (∀ C x, BUClosed Q e o A B C → BULive Q e o A B x → BUFree Q e o A B C x →
    ∃ y z r a b, (C y ∨ SameRow Q x y) ∧ ¬ SameRow Q x z ∧
    BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧ BLoAt Q e o A B h r p a b x y z) ∧
    ∀ i G j m, BORepeat Q e o (BUCoeff Q e o A B h) i G → IntrinsicSum Q i e j →
      BGbEight Q e m →
      (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BLoTail Q e o A B h i j r m G a b x y z)) ∧
    (∀ c, rc_count Q e o c → BVOutside Q e o (fun p =>
      ∀ i G j m g q v n r a b x y z,
      BORepeat Q e o (BUCoeff Q e o A B h) i G → ¬ SameRow Q i o →
      BGbEight Q e m → rc_count Q e o g → IntrinsicSum Q g e p →
      rpow_at Q e o g i q → rpow_at Q e o p j v →
      rc_count Q e o n → ¬ SameRow Q n o → Within Q e o n c →
      ¬ BLoLine Q e o A B r m q v p n G a b x y z)) ∧
    ∀ i G j m g p q v n, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      IntrinsicSum Q i e j → BGbEight Q e m → CountPrime Q e o p →
      rc_count Q e o g → IntrinsicSum Q g e p → rpow_at Q e o g i q →
      rpow_at Q e o p j v → rc_count Q e o n → ¬ SameRow Q n o →
      (¬ SameRow Q i o → ∀ l F, BSqAt Q e o A B m q v e p n l F G →
        ∀ t d l k, BOTotal Q e o (BAOnes Q e) n t →
      am_mul Q e o m g d → am_mul Q e o m t l → IntrinsicSum Q t l k → Within Q e o d k) ∧
      ∀ r s a b x y z, rc_count Q e o r → Box Q e o A r → Box Q e o B r →
        BCeWide Q e o r p → rc_count Q e o s → BLoRoom Q e o r s → BCeWide Q e o s p →
        BCeIn Q e o r a b →
        (BLoLine Q e o A B r m q v p n G a b x y z ↔
        BSqFace Q e o A B m q v p n G ∧
        BZkOn Q e o r (BUPoint Q e o A B) a b x ∧
        BZkOn Q e o r (BUPoint Q e o A B) a b y ∧
        BZkOn Q e o r (BUPoint Q e o A B) a b z ∧
        ∃ u t, IntrinsicSum Q x y u ∧ IntrinsicSum Q u z t ∧ am_mul Q e o a a t)

theorem blo_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BLoResult Q e o K L := by
  refine ⟨bfr_result w sol ee kc lc,fun _ hr => blo_room w hr,?_⟩
  intro A B hA hB h mask nh
  refine ⟨fun _ => blo_rank w hA hB mask nh,?_,fun _ hc => blo_escape w hA hB mask hc,?_⟩
  · intro C x closed pt free
    exact blo_direction w hA hB mask nh closed pt free
  intro i G j m g p q v n path ij eight hp hf fe fy pv hn nn
  refine ⟨fun ni _ _ pass => blo_limit w hA hB mask path ni eight hp hf fe fy pv hn nn pass,?_⟩
  intro r s a b x y z hr ar br wide hs room ws ab
  exact blo_exact w hr ar br mask path ij eight hp wide hf fe fy pv hn nn hs room ws ab

/-- The locked input. Record the result only after constructing it. -/
theorem blo_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BLoResult Q e o K L ∧ hs_member K L (BLoResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := blo_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BLoResult
#print axioms blo_result
#print axioms blo_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

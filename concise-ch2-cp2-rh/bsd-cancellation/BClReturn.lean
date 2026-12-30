import BClPair
import BClForced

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

/-- The center tests at every depth, simultaneous marks on the
    supplied pair, and signed cancellation on the actual totals. -/
def BClResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BObResult Q e o K L ∧ BClPair Q e o ∧
  (∀ F, BOData Q e o F → ∀ d, rc_count Q e o d → ¬ SameRow Q d o → BClFlip Q e o F d →
    ∀ n m a b x, rc_count Q e o n → ¬ SameRow Q n o → am_mul Q e o d n m →
      BOTotal Q e o (BSmSize Q e o F) n a → BOTotal Q e o (BSmSize Q e o F) m b →
      BSmSize Q e o (BOTotal Q e o F) m x →
      ∃ c, rc_count Q e o c ∧ IntrinsicSum Q x c b ∧ Within Q e o a c) ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      BCnSample Q e o (BUCoeff Q e o A B h) G i ∧
      (∀ m, rc_count Q e o m → ¬ SameRow Q m o →
        ∃ a x c, BClLoss Q e o G m a x c ∧
          (∀ u v, BOTotal Q e o (fun i z => BNpPart Q e o G i i z) m u →
            BOTotal Q e o (fun i z => BNpPart Q e o (BNpFlip Q o G) i i z) m v →
            (Within Q e o u v ∧ IntrinsicSum Q u u c) ∨
              (Within Q e o v u ∧ IntrinsicSum Q v v c)) ∧
          ∀ g j H b y d, BUMask Q e o A B g → SameRow Q i j →
            BORepeat Q e o (BUCoeff Q e o A B g) j H → BClLoss Q e o H m b y d →
            SameRow Q a b ∧ SameRow Q x y ∧ SameRow Q c d) ∧
      ∀ H, BVList Q e o A B i H → BVOutside Q e o (BCnMark Q e o A B h i H G)) ∧
    (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h → BUCoeff Q e o A B h p o →
      BClAt Q e o (BUCoeff Q e o A B h) p) ∧
    ((SameRow Q A o ∨ SameRow Q B o) →
      ∀ U, BVOutside Q e o U → ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
        ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧
          BUCoeff Q e o A B h p o ∧ U p ∧ BClAt Q e o (BUCoeff Q e o A B h) p)

theorem bcl_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BClResult Q e o K L := by
  have old := bob_result w sol ee kc lc
  refine ⟨old,bcl_both w old.1,fun _ data _ hd nd flip _ _ _ _ _ =>
    bcl_save w data hd nd flip,?_⟩
  intro A B hA hB h mask nh
  exact ⟨fun _ _ path => ⟨bcl_sample w hA hB mask nh path,bcl_forced w hA hB mask path,
    fun _ => bcl_marks w hA hB mask nh path⟩,fun _ => bcl_at w hA hB mask nh,
    bcl_select w hA hB mask nh⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bcl_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BClResult Q e o K L ∧ hs_member K L (BClResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bcl_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BClResult
#print axioms bcl_result
#print axioms bcl_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

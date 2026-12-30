import BEnLayer
import BEnEight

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

/-- The same table both identifies cube length and enters the
    growth estimates. Only the former concerns exact agreement. -/
def BEnResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BRcResult Q e o K L ∧
  (∃ q c h C F R, IntrinsicSum Q e e q ∧ CountPrime Q e o q ∧ hs_cube Q e o q c ∧
      BUMask Q e o o c h ∧ ¬ SameRow Q h o ∧ BCuCorners Q e o o c e C F R ∧
      BEnCompare Q e o o c q e C R ∧
      BVOutside Q e o (fun p => ∀ G, BORepeat Q e o (BUCoeff Q e o o c h) e G →
        BEnMatch Q e o o c q R (BOTotal Q e o G) p)) ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ q, IntrinsicSum Q e e q → CountPrime Q e o q →
      (∀ j C F R, BCuCorners Q e o A B j C F R → ¬ SameRow Q j o →
        BEnCompare Q e o A B q j C R) ∧
      (∀ j C F R, BCuCorners Q e o A B j C F R →
        BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
          ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
            (BEnMatch Q e o A B q R (BOTotal Q e o G) p ↔ SameRow Q i j) ∧
            ∀ H, BORepeat Q e o (BUCoeff Q e o A B h) j H →
              (BEnMatch Q e o A B q R (BOTotal Q e o G) p ↔
                BOAgree Q e o (BOTotal Q e o G) (BOTotal Q e o H)))) ∧
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        (∀ t, BOTotal Q e o G q t → IntrinsicSum Q q i t) ∧
        ∀ C, BUChain Q e o A B i C ↔ ∃ j F R, BCuCorners Q e o A B j C F R ∧
          BVOutside Q e o (BEnMatch Q e o A B q R (BOTotal Q e o G))) ∧
    ∀ i j G, BORepeat Q e o (BUCoeff Q e o A B h) i G → IntrinsicSum Q i e j →
      ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
        BEnAtDepth Q e o (BUCoeff Q e o A B h) G i j ∧
        BEnAtDepth Q e o (BUCoeff Q e o A B h) (BSpRough Q e o t G) i j

theorem ben_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BEnResult Q e o K L := by
  refine ⟨brc_result w sol ee kc lc,ben_eight w kc lc,?_⟩
  intro A B hA hB h mask nh
  refine ⟨?_,fun _ _ _ path ij _ => ben_layer w hA hB mask nh path ij⟩
  intro q two prime
  exact ⟨fun _ _ _ _ => ben_compare w hA hB mask nh two prime,
    fun _ _ _ _ => ben_nodes w hA hB mask nh two prime,
    fun _ _ path => ⟨fun _ => ben_two w hA hB mask two prime path,
      fun _ => ben_chain w hA hB mask nh two prime path⟩⟩

/-- The locked input. Record the result only after constructing it. -/
theorem ben_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BEnResult Q e o K L ∧ hs_member K L (BEnResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := ben_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BEnResult
#print axioms ben_result
#print axioms ben_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BSgSeed
import BSgCube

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

/-- The local test and the growth comparison use the same recovered
    coefficient. The equivalence with the growth bound is still open. -/
def BSgResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BRvResult Q e o K L ∧
  (∀ i, Turn Q e o i → BSgSeed Q e o K L i) ∧
  (∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (∀ s H, BCuList Q e o A B s H →
        (BSgFit Q e o A B H G ↔ SameRow Q s i) ∧
        ∀ d, IntrinsicSum Q s d i →
          BVOutside Q e o (fun p => BSgAt Q e o A B H G p ↔ BPEven Q e o p d)) ∧
      (∀ r, rc_count Q e o r →
        BVOutside Q e o (BSgMoving Q e o (BUCoeff Q e o A B h) G i r)) ∧
      ∀ d a, rc_count Q e o d → ¬ SameRow Q d o → G d a → ¬ SameRow Q a o →
        ∀ t, rc_count Q e o t → ¬ SameRow Q t o → CountDvd Q e o d t →
          ¬ SameRow Q d e → ∀ j k, rc_count Q e o j → ¬ SameRow Q j o →
          IntrinsicSum Q i j k → BOFades Q e o (BUCoeff Q e o A B h) k →
          BRvCross Q e o (BSlSlice Q e o d t G) (BSlSlice Q e o e t G)) ∧
  ∀ n, IntrinsicSum Q e e n → CountPrime Q e o n →
    ∀ s d t, rpow_at Q e o n s d → am_mul Q e o n d t →
      (BUBSD Q e o ↔ ∀ A B, Whole Q e o A → Whole Q e o B →
        ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o → BSgClaim Q e o n t A B h) ∧
      ∀ A B, Whole Q e o A → Whole Q e o B →
        ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
        BSgCube Q e o n t A B h ∧
        ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
          (BUIndependent Q e o A B i ↔ BSgRealize Q e o A B n t G) ∧
          (¬ SameRow Q i o → ∀ C F, BSgBuild Q e o A B n t G C F ↔
            ∃ l, BVPick Q e o A B l C F) ∧
          ∀ l, IntrinsicSum Q i e l → ¬ SameRow Q i o →
            ∀ j k, rc_count Q e o j → ¬ SameRow Q j o → IntrinsicSum Q l j k →
            BOFades Q e o (BUCoeff Q e o A B h) k →
            BRvCross Q e o (BMoGap Q e o n d t (BODiv Q e o G))
              (BSlSlice Q e o e t (BODiv Q e o G))

theorem bsg_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BSgResult Q e o K L := by
  have base := brv_result w kc lc
  refine ⟨base,fun i hi => bsg_seed w (base.1.1.1.2.1 i hi),?_,?_⟩
  · intro A B hA hB h mask nh i G path
    refine ⟨fun _ _ marks => ⟨bsg_fit w hA hB mask nh marks path,
      fun _ => bsg_gap w hA hB mask nh marks path⟩,
      fun _ => bsg_moving w hA hB mask nh path,?_⟩
    exact fun _ _ hd nd da na _ => bsg_slices w hA hB mask path hd nd da na
  intro n two prime s d t pow nt
  refine ⟨bsg_bridge w two prime pow nt,?_⟩
  intro A B hA hB h mask nh
  have reach := bmo_reach w two prime hA hB mask nh pow nt
  refine ⟨bsg_cube w two prime hA hB mask nh reach,?_⟩
  intro i G path
  exact ⟨bsg_rank w hA hB mask nh path reach,
    fun ni _ _ => bsg_build w hA hB mask nh path ni reach,
    fun _ => bsg_difference w two prime hA hB mask pow nt path⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bsg_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BSgResult Q e o K L ∧ hs_member K L (BSgResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bsg_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BSgResult
#print axioms bsg_result
#print axioms bsg_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

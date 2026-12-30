import BPoEight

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

/-- Keep the same coefficient and the preceding tests. At each turn
    the prime cube supplies a first independent choice. For a general
    integral pair we identify the first step and the possible last steps. -/
def BPoResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BCnResult Q e o K L ∧
  (∃ i, Turn Q e o i) ∧ (∀ i, Turn Q e o i → BPoEight Q e o K L i) ∧
  ∀ n, IntrinsicSum Q e e n → CountPrime Q e o n →
    ∀ A B, Whole Q e o A → Whole Q e o B →
      (∀ k, Whole Q e o k → BPEven Q e o n k →
        BUClosed Q e o A B (BPoFamily Q e o A B n k) ∧
        ∀ x, BPoFamily Q e o A B n k x → BUFree Q e o A B (fun _ => False) x) ∧
      (∀ j x, am_mul Q e o n n j → BPoFamily Q e o A B n n x →
        (∀ d, rc_count Q e o d → ¬ SameRow Q d o →
          (BPoRatio Q e o A B n x d ↔ ∃ k q c, rpow_at Q e o j k q ∧ rc_count Q e o c ∧
            ¬ BPEven Q e o n c ∧ am_mul Q e o q c d)) ∧
        (∀ i d, rpow_at Q e o n i d →
          (BPoRatio Q e o A B n x d ↔ ∃ k, rpow_at Q e o j k d))) ∧
      ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
        (∀ r s, am_mul Q e o h n r → IntrinsicSum Q r e s →
          ((BUIndependent Q e o A B e ↔ BPoPoint Q e o A B n) ∧
            (BUIndependent Q e o A B e ↔ ∃ F, BVList Q e o A B s F)) ∧
          ∀ F, BVList Q e o A B s F → BPoFound Q e o A B n F) ∧
        (∀ C x, BUClosed Q e o A B C → BULive Q e o A B x →
          (BUFree Q e o A B C x ↔ BPoWitness Q e o A B n C x) ∧
          (BUFree Q e o A B C x → ∃ z, BPoFamily Q e o A B n n z ∧
            BUSpan Q e o A B C x z ∧ BUFree Q e o A B C z)) ∧
        (∀ i, BUAdvance Q e o A B i ↔ ∃ C z, BUChain Q e o A B i C ∧
          BPoFamily Q e o A B n n z ∧ BPoWitness Q e o A B n C z) ∧
        (∀ j x, am_mul Q e o n n j → BPoFamily Q e o A B n n x →
          ∀ k d, rpow_at Q e o j k d → BPoRatio Q e o A B n x d) ∧
        ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
          (BPoPoint Q e o A B n → BCnSample Q e o (BUCoeff Q e o A B h) G i) ∧
          (¬ SameRow Q i o → ∀ x, BPoFamily Q e o A B n n x →
            (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BPoMoving Q e o A B n x G))

theorem bpo_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BPoResult Q e o K L := by
  have base := bp_result w kc lc
  refine ⟨bcn_result w kc lc,base.1.1,fun _ hi => bpo_eight w base hi,?_⟩
  intro n two prime A B hA hB
  refine ⟨fun _ hk ek => ⟨bpo_closed w two prime hA hB hk ek,
    fun _ => bpo_free w two prime hA hB hk ek⟩,
    fun _ _ nn pt => ⟨fun _ => bpo_exact w two prime nn hA hB pt,
      fun _ _ => bpo_column w two prime nn hA hB pt⟩,?_⟩
  intro h mask nh
  exact ⟨fun _ _ hn rs => ⟨bpo_first w two prime hA hB mask nh hn rs,
      fun _ => bpo_extract w two prime hA hB mask nh hn rs⟩,
    fun _ _ old pt => ⟨bpo_witness w two prime hA hB mask nh old pt,
      bpo_span w two prime hA hB mask nh old pt⟩,
    fun _ => bpo_relative w two prime hA hB mask nh,
    fun _ _ nn pt _ _ => bpo_ratio w two prime nn hA hB pt,
    fun _ _ path => ⟨bpo_sample w two prime hA hB mask nh path,
      fun ni _ => bpo_moving w two prime hA hB mask nh path ni⟩⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bpo_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BPoResult Q e o K L ∧ hs_member K L (BPoResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bpo_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BPoResult
#print axioms bpo_result
#print axioms bpo_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BGdRank
import BGdSame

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

/-- The same two cells fix the equation for every depth. A single
    successful removal on a retained grid recovers an ordered selection
    with the original marks and span. The last equivalence keeps the
    general rank question open on the very same signed totals. -/
def BGdResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BViResult Q e o K L ∧ ∃ f,
  (∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
      ∃ t s, BGdPins Q e o f K L A B p t s ∧ BGdSame Q e o f K L A B h p t s) ∧
    (∃ n, IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧
      (BUIndependent Q e o A B e ↔
        ∃ p m x y, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ am_mul Q e o p p m ∧
          BGdCell Q e o f K L A B p m x y ∧ BPoAt Q e o n n x)) ∧
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (BUIndependent Q e o A B i ↔ BGdRank Q e o f K L A B h (BOTotal Q e o G)) ∧
      (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BViRead Q e o G) ∧
      ∀ C F,
        (BVPick Q e o A B i C F ↔
          BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
            (∃ t s, BGdPins Q e o f K L A B p t s) ∧
            BGdTest Q e o f K L A B p (BOTotal Q e o G) C F)) ∧
        (BVPick Q e o A B i C F ↔ ∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧
            BGdTest Q e o f K L A B p (BOTotal Q e o G) C F)) ∧
  (BUBSD Q e o ↔ ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (BGdRank Q e o f K L A B h (BOTotal Q e o G) ↔ BViRead Q e o G))

theorem bgd_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BGdResult Q e o K L := by
  have base := bvi_result w sol ee kc lc
  refine ⟨base,f,?_,?_⟩
  · intro A B hA hB h mask nh
    obtain ⟨_,⟨n,two,prime,_⟩,_⟩ := (bu_mask w hA hB).2 h mask
    refine ⟨bv_map (bgd_pins w kc lc hA hB mask nh) ?_,
      ⟨n,two,prime,bgd_first w kc lc hA hB mask nh two prime⟩,?_⟩
    · rintro p hp ⟨ph,t,s,pins⟩
      exact ⟨ph,t,s,pins,bgd_same w hA hB mask hp pins⟩
    intro i G path
    exact ⟨bgd_rank w sol ee kc lc hA hB mask nh path,
      base.2.2.2.1 A B hA hB h mask nh i G path,
      fun _ _ => bgd_pick w sol ee kc lc hA hB mask nh path⟩
  refine base.2.2.2.2.trans ?_
  constructor
  · intro claim A B hA hB h mask nh i G path
    exact (bgd_rank w sol ee kc lc hA hB mask nh path).symm.trans
      (claim A B hA hB h mask nh i G path)
  intro claim A B hA hB h mask nh i G path
  exact (bgd_rank w sol ee kc lc hA hB mask nh path).trans
    (claim A B hA hB h mask nh i G path)

/-- The locked input. Record the result only after constructing it. -/
theorem bgd_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BGdResult Q e o K L ∧ hs_member K L (BGdResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bgd_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BGdResult
#print axioms bgd_result
#print axioms bgd_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

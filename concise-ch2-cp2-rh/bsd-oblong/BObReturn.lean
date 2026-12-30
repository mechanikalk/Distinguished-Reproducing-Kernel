import BObClaim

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

/-- Each cut and its normalization are forced. Exactly the first n
    coefficient rows are recovered from the first n differences.
    For the same actual layer, record separately the length encoded
    at two, the error at every cut, and the test at all large cuts. -/
def BObResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BRootResult Q e o K L ∧
  (∀ G, BOData Q e o G →
    (∀ r, rc_count Q e o r → ¬ SameRow Q r o →
      ∃ c z, BObEdge Q e o G r c z ∧ rc_count Q e o c ∧ ¬ SameRow Q c o ∧ Whole Q e o z ∧
        ∀ a b, BObEdge Q e o G r a b → SameRow Q c a ∧ SameRow Q z b) ∧
    (∀ H, BOData Q e o H → ∀ n, rc_count Q e o n →
      (BObMatch Q e o G H n ↔
        ∀ i u v, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
          G i u → H i v → SameRow Q u v)) ∧
    ∀ r c z y h u v j, rc_count Q e o r → ¬ SameRow Q r o →
      BObEdge Q e o G r c z → BOTotal Q e o G r y →
      BOScan Q e o (BSmSize Q e o G) o r h → am_mul Q e o c y u →
      am_mul Q e o c h v → IntrinsicSum Q v v j → BCnGap Q e o u z j) ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∃ r, IntrinsicSum Q e e r ∧ CountPrime Q e o r ∧ CountDvd Q e o r h ∧
    (BUClaim Q e o A B h ↔
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      ∀ c z, BObEdge Q e o G r c z →
        ((∃ j C y, BUChain Q e o A B j C ∧ IntrinsicSum Q r j y ∧ am_mul Q e o c y z) ↔
          BObSmall Q e o G)) ∧
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (∀ j H, BORepeat Q e o (BUCoeff Q e o A B h) j H → ∀ p, CountPrime Q e o p →
        (BObMatch Q e o G H p ↔ SameRow Q i j)) ∧
      (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BObSmall Q e o G) ∧
      ∀ c z, BObEdge Q e o G r c z →
        (∃ y, IntrinsicSum Q r i y ∧ am_mul Q e o c y z) ∧
        (BUIndependent Q e o A B i ↔
          ∃ j C y, BUChain Q e o A B j C ∧ IntrinsicSum Q r j y ∧ am_mul Q e o c y z)

theorem bob_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BObResult Q e o K L := by
  refine ⟨broot_result w sol ee kc lc,?_,?_⟩
  · intro G data
    refine ⟨?_,fun _ out _ => bob_exact w data out,
      fun _ _ _ _ _ _ _ _ => bob_balance w data⟩
    intro r hr nr
    obtain ⟨c,z,edge⟩ := bob_supply w data hr nr
    obtain ⟨hc,nc,hz⟩ := bob_valid w data hr nr edge
    exact ⟨c,z,edge,hc,nc,hz,fun _ _ => bob_unique w data hr nr edge⟩
  intro A B hA hB h mask nh
  obtain ⟨_,⟨r,two,prime,hit⟩,_⟩ := (bu_mask w hA hB).2 h mask
  refine ⟨r,two,prime,hit,bob_claim w hA hB mask nh two prime hit,?_⟩
  intro i G path
  exact ⟨fun _ _ other _ => bob_depth w hA hB mask path other,
    bob_fades w hA hB mask nh path,fun _ _ edge =>
      ⟨bob_head w hA hB mask path two prime hit edge,
        bob_rank w hA hB mask path two prime hit edge⟩⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bob_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BObResult Q e o K L ∧ hs_member K L (BObResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bob_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BObResult
#print axioms bob_result
#print axioms bob_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

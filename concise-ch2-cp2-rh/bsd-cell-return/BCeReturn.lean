import BCeRank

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

/-- Keep the same equation, coefficient, actual totals, and ordered
    spans. The observed depth j is arbitrary even for a chain of length i. -/
def BCeResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BUlResult Q e o K L ∧
  (∀ r, rc_count Q e o r → BVOutside Q e o (fun p => BCeWide Q e o r p)) ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ i C F, BCeTrial Q e o A B i C F → ¬ ¬ BUIndependent Q e o A B i) ∧
    (∀ r, rc_count Q e o r → Box Q e o A r → Box Q e o B r →
      (∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ BCeWide Q e o r p) ∧
      (∀ n, CountPrime Q e o n → ∃ l, BCeTotal Q e o A B h n r l) ∧
      (∀ n s a b, rc_count Q e o s → Within Q e o r s →
        BCeTotal Q e o A B h n r a → BCeTotal Q e o A B h n s b → Within Q e o a b) ∧
      ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h → BCeWide Q e o r p →
      (∀ x y t, BCeIn Q e o r x y → BVCell Q e o p x y t →
        (BUHit Q e o A B p t ↔ BUPoint Q e o A B x y)) ∧
      ∀ j G, BORepeat Q e o (BUCoeff Q e o A B h) j G →
      (∀ i C F, BCeTrial Q e o A B i C F → (∀ x y, F x y → BCeIn Q e o r x y) →
        (BVPick Q e o A B i C F ↔ BCeFit Q e o A B p j i F (BOTotal Q e o G))) ∧
      ∀ k F, BCeList Q e o r k F →
        (BCeFit Q e o A B p j k F (BOTotal Q e o G) ↔
          ∀ x y, F x y → BUPoint Q e o A B x y) ∧
        ∃ a s v z t, BARead Q e o A B p F a s ∧ BGdJump Q e o (BOTotal Q e o G) p v ∧
          IntrinsicSum Q a v z ∧ IntrinsicSum Q p j t ∧
          ∃ m b l, am_mul Q e o p p m ∧ CountRead Q e o (BCeMiss Q e o A B p F) m b l ∧
            (∀ x, IntrinsicSum Q z k x ↔ IntrinsicSum Q t b x) ∧
            (SameRow Q b o ↔ ∀ x y, F x y → BUPoint Q e o A B x y)) ∧
    (∀ n, IntrinsicSum Q e e n → CountPrime Q e o n →
      (∀ j G, BORepeat Q e o (BUCoeff Q e o A B h) j G →
        (BUIndependent Q e o A B e ↔ BCePositive Q e o A B h n j G)) ∧
      (BUIndependent Q e o A B e → ∀ k, rc_count Q e o k →
        ∃ r, rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧
          ∀ s l, rc_count Q e o s → Within Q e o r s →
            BCeTotal Q e o A B h n s l → Within Q e o k l)) ∧
    ∀ i j G, BORepeat Q e o (BUCoeff Q e o A B h) j G →
      (BUIndependent Q e o A B i ↔
        ∃ C F r p, BCeTrial Q e o A B i C F ∧ rc_count Q e o r ∧
          Box Q e o A r ∧ Box Q e o B r ∧ (∀ x y, F x y → BCeIn Q e o r x y) ∧
          CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ BCeWide Q e o r p ∧
          BCeFit Q e o A B p j i F (BOTotal Q e o G))

theorem bce_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BCeResult Q e o K L := by
  refine ⟨bul_result w sol ee kc lc,fun _ => bce_wide w,?_⟩
  intro A B hA hB h mask nh
  refine ⟨fun _ _ _ => bce_freedom,?_,?_,fun _ _ _ => bce_rank w hA hB mask nh⟩
  · intro r hr ar br
    have hh := ((bu_mask w hA hB).2 h mask).1
    refine ⟨bce_prime w hh nh hr,fun _ => bce_common w hr ar br mask nh,
      fun _ _ _ _ => bce_mono w hr ar br mask nh,?_⟩
    intro p hp ph wide
    refine ⟨fun _ _ _ => bce_hit w hr ar br hp wide,?_⟩
    intro j G path
    refine ⟨fun _ _ _ trial inside => bce_pick w hr ar br mask hp ph wide trial inside path,?_⟩
    intro k F list
    obtain ⟨a,s,v,z,t,read,jump,av,pj⟩ := bce_supply w hr ar br mask hp wide list path
    exact ⟨bce_fit w hr ar br mask hp ph wide list path,a,s,v,z,t,read,jump,av,pj,
      bce_read w hr ar br mask hp ph wide list path read jump av pj⟩
  intro n two prime
  exact ⟨fun _ _ => bce_first w hA hB mask nh two prime,
    fun ind _ => bce_many w hA hB mask nh two prime ind⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bce_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BCeResult Q e o K L ∧ hs_member K L (BCeResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bce_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BCeResult
#print axioms bce_result
#print axioms bce_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

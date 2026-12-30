import BGbRank
import BGbJoint
import BGbCollapse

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

/-- Keep the two original readings on the very same pass. In the
    joint test take k = j for the original depth. The first test uses
    no marked list or span. -/
def BGbResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BGeResult Q e o K L ∧
  ∃ m n, BGbEight Q e m ∧ IntrinsicSum Q e e n ∧ CountPrime Q e o n ∧
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
  ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → ∀ j, IntrinsicSum Q i e j →
    (BOFades Q e o (BUCoeff Q e o A B h) j ↔
      ∀ p N, CountPrime Q e o p → ¬ CountDvd Q e o p h → BUCount Q e o A B p N →
      ∃ a y v u, rc_count Q e o a ∧ IntrinsicSum Q a e p ∧
        rpow_at Q e o a i y ∧ rpow_at Q e o p j v ∧ am_mul Q e o N y u ∧
        BGbCheck Q e o m v u (BODiv Q e o (BFsKeep Q o (fun x => ¬ BFsInside Q e o p x) G))) ∧
    (∀ k, rc_count Q e o k →
      ((∀ t, rc_count Q e o t → ∃ p r C F, CountPrime Q e o p ∧ Smaller Q e o t p ∧
          ¬ CountDvd Q e o p h ∧ rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧
          BCeWide Q e o r p ∧ BCeTrial Q e o A B k C F ∧ (∀ x y, F x y → BCeIn Q e o r x y) ∧
          BGbAt Q e o A B i j m k p F G) ↔
          BUIndependent Q e o A B k ∧ BOFades Q e o (BUCoeff Q e o A B h) j)) ∧
    ((∃ r b, rc_count Q e o r ∧ Box Q e o A r ∧ Box Q e o B r ∧ rc_count Q e o b ∧
        BGbRange Q e o A B h n r i j m e b G) ↔
        BOFades Q e o (BUCoeff Q e o A B h) j ∧ BUIndependent Q e o A B e) ∧
    ((∀ r, rc_count Q e o r → Box Q e o A r → Box Q e o B r →
        BGbTail Q e o A B h n r i j m o G) ↔
        BOFades Q e o (BUCoeff Q e o A B h) j ∧ ¬ BUIndependent Q e o A B e) ∧
    ∀ r, rc_count Q e o r → Box Q e o A r → Box Q e o B r →
      (∀ l, BCeTotal Q e o A B h n r l →
        (∀ a b, rc_count Q e o b → (BGbRange Q e o A B h n r i j m a b G ↔
          BOFades Q e o (BUCoeff Q e o A B h) j ∧ Within Q e o a l ∧ Within Q e o l b)) ∧
        (∀ k, rc_count Q e o k → (BGbTail Q e o A B h n r i j m k G ↔
          BOFades Q e o (BUCoeff Q e o A B h) j ∧ SameRow Q k l))) ∧
      ∀ p, CountPrime Q e o p → BCeWide Q e o r p →
        (∀ k F N, BUCount Q e o A B p N → BCeList Q e o r k F →
          (∀ x y, F x y → BUPoint Q e o A B x y) →
          (BGbAt Q e o A B i j m k p F G ↔
          ∃ a y v u, rc_count Q e o a ∧ IntrinsicSum Q a e p ∧
            rpow_at Q e o a i y ∧ rpow_at Q e o p j v ∧ am_mul Q e o N y u ∧
            BGbCheck Q e o m v u (BODiv Q e o (BFsKeep Q o (fun x => ¬ BFsInside Q e o p x) G)))) ∧
        (¬ CountDvd Q e o p h → BOFades Q e o (BUCoeff Q e o A B h) j →
          ∀ k C F, rc_count Q e o k → BCeTrial Q e o A B k C F →
            (∀ x y, F x y → BCeIn Q e o r x y) → (BGbAt Q e o A B i j m k p F G ↔ BVPick Q e o A B k C F))

theorem bgb_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BGbResult Q e o K L := by
  obtain ⟨m,eight⟩ := bgb_eight w
  obtain ⟨n,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have prime : CountPrime Q e o n :=
    ⟨rc_succ (count_one w) two,ri_two_live w two,fun ne => am_one_live w (rc_injective w two oe ne),
      fun _ _ ha hb => factor_two w ha hb two⟩
  refine ⟨bge_result w sol ee kc lc,m,n,eight,two,prime,?_⟩
  intro A B h hA hB mask nh i G path j ij
  refine ⟨bgb_solo w hA hB mask nh path ij eight,
    fun _ => bgb_joint w hA hB mask nh path ij eight,
    bgb_rank w hA hB mask nh two prime path ij eight,
    bgb_zero w hA hB mask nh two prime path ij eight,?_⟩
  intro r hr ar br
  refine ⟨fun _ common => ⟨fun _ _ => bgb_range w hr ar br mask nh prime common path ij eight,
    fun _ => bgb_tail w hr ar br mask nh prime common path ij eight⟩,?_⟩
  intro p hp wide
  exact ⟨fun _ _ _ => bgb_collapse w hr ar br mask hp wide,
    fun ph fade _ _ _ hk => bgb_fit w hr ar br mask path ij eight fade hk hp ph wide⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bgb_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BGbResult Q e o K L ∧ hs_member K L (BGbResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bgb_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BGbResult
#print axioms bgb_result
#print axioms bgb_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

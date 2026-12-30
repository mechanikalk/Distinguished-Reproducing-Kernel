import BSimOrdered
import BSimTest
import BSimTotal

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

/-- All observations use the original coefficient and prior signed
    selections. The last equivalence is a growth test at a free
    step. The uniform observations alone do not assert its bound. -/
def BSimResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BAmResult Q e o K L ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ C t, BUClosed Q e o A B C → rc_count Q e o t → ¬ SameRow Q t o →
      ∀ x, BULive Q e o A B x → BUFree Q e o A B C x →
        ∃ z, BULive Q e o A B z ∧ (∀ p, CountPrime Q e o p → CountDvd Q e o p t → BPoAt Q e o p p z) ∧
          BUSpan Q e o A B C x z ∧ BUFree Q e o A B C z) ∧
    (∀ i C F, BVPick Q e o A B i C F ↔
      ∃ G, BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
        ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
        ∃ a, rc_count Q e o a ∧ ∀ b l t, rc_count Q e o b → ¬ SameRow Q b o →
          rc_count Q e o l → rc_count Q e o t → Within Q e o a b → Within Q e o b l →
          ∃ s, rc_count Q e o s ∧ Within Q e o t s ∧ BSimRun Q e o A B h k b l t i C F G s) ∧
    (∀ i, BUIndependent Q e o A B i ↔ ∃ C F,
      ∃ G, BORepeat Q e o (BUCoeff Q e o A B h) i G ∧
        ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
        ∃ a, rc_count Q e o a ∧ ∀ b l t, rc_count Q e o b → ¬ SameRow Q b o →
          rc_count Q e o l → rc_count Q e o t → Within Q e o a b → Within Q e o b l →
          ∃ s, rc_count Q e o s ∧ Within Q e o t s ∧ BSimRun Q e o A B h k b l t i C F G s) ∧
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (∀ F b l t s x y z, BSimRange Q e o A B h F G b l t s x y z →
        ∀ c p, rc_count Q e o c → ¬ SameRow Q c o → Within Q e o b c → Within Q e o c l →
        CountPrime Q e o p → BVAt Q e o p z c →
        ∀ j H N, BORepeat Q e o G j H → rc_count Q e o N → Within Q e o N l →
        ∃ a v r s d m, G p a ∧ H p v ∧
          BGdJump Q e o (BOTotal Q e o G) p a ∧ BGdJump Q e o (BOTotal Q e o H) p v ∧
          IntrinsicSum Q a j v ∧ BOTotal Q e o H N r ∧
          BOTotal Q e o (fun q z => ∃ t, am_mul Q e o p q t ∧ H t z) N s ∧
          am_mul Q e o a r d ∧ am_mul Q e o j r m ∧ IntrinsicSum Q d m s ∧
          ∀ b₁ a₁ n u, BOrLoss Q e o A B h F G b₁ p a₁ n → BKAt Q e o H n p u →
            ∃ v₁ d₁ m₁, BKAt Q e o (fun q z => ∃ t, am_mul Q e o p q t ∧ H t z) n p v₁ ∧
              am_mul Q e o a u d₁ ∧ am_mul Q e o j u m₁ ∧ IntrinsicSum Q d₁ m₁ v₁) ∧
      ∀ C F, BVPick Q e o A B i C F →
      ∀ u, BULive Q e o A B u → BUFree Q e o A B C u →
        (∃ a, rc_count Q e o a ∧ ∀ b l t,
          Within Q e o a b → rc_count Q e o l → rc_count Q e o t →
          ∃ s x y z, rc_count Q e o s ∧
            BUSpan Q e o A B C u x ∧ BUFree Q e o A B C x ∧ ¬ BUSpan Q e o A B C x u ∧
            BSimRange Q e o A B h F G b l t s x y z) ∧
        ∀ j, IntrinsicSum Q i e j →
          (BOFades Q e o (BUCoeff Q e o A B h) j ↔
            ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
            ∃ b, rc_count Q e o b ∧ ∀ c l t s x y z, rc_count Q e o c → ¬ SameRow Q c o →
              Within Q e o b c → Within Q e o c l →
              BUSpan Q e o A B C u x → BUFree Q e o A B C x → ¬ BUSpan Q e o A B C x u →
              BSimRange Q e o A B h F G c l t s x y z →
              ∀ p a n m v, CountPrime Q e o p → BVAt Q e o p z c →
                IntrinsicSum Q n e m → BVCell Q e o p x z m →
                BOrLoss Q e o A B h F G c p a n → BKAt Q e o (BODiv Q e o G) n p v →
                ∀ v₁ v₂ n₁, am_mul Q e o p v v₁ → am_mul Q e o k v₁ v₂ →
                  am_mul Q e o n n n₁ → Box Q e o v₂ n₁)

theorem bsim_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BSimResult Q e o K L := by
  refine ⟨bam_result w sol ee kc lc,?_⟩
  intro A B hA hB h mask nh
  refine ⟨fun _ _ => bsim_meet w hA hB mask nh,
    fun _ _ _ => bsim_ordered w hA hB mask nh,
    fun _ => bsim_independent w hA hB mask nh,?_⟩
  intro i G path
  refine ⟨bsim_total w hA hB mask path,?_⟩
  intro C F pick u live free
  obtain ⟨chain,list,_⟩ := bv_forget w pick
  have old := (bu_closed w chain).2
  exact ⟨bsim_supply w hA hB mask nh path list old live free,
    fun _ ij => bsim_test w hA hB mask nh path ij list old live free⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bsim_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BSimResult Q e o K L ∧ hs_member K L (BSimResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bsim_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BSimResult
#print axioms bsim_result
#print axioms bsim_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

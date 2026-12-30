import BCvSlice
import BCvGaps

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

/-- On every nonsingular input the first sum passes at all depths.
    The simultaneous interval bounds and active spacings do not
    require independence. The two tests for the double totals remain
    equivalences. Neither test is assumed or concluded unconditionally. -/
def BCvResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BOpResult Q e o K L ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
  ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
  (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    BCrSmall Q e o G ∧
    (∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ BGrLinear Q e o k G) ∧
    BOpSlice Q e o (BUCoeff Q e o A B h) G i ∧
    (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BCvGaps Q e o G) ∧
    (BOFades Q e o (BUCoeff Q e o A B h) i ↔
      ∀ l, rc_count Q e o l → ¬ SameRow Q l o →
        ∃ a u, rc_count Q e o a ∧ rc_count Q e o u ∧ ¬ SameRow Q u o ∧
        ∃ b, rc_count Q e o b ∧
          ∀ x v y s, rc_count Q e o x → ¬ SameRow Q x o → Within Q e o b x →
            CongruentCount Q e o u x a → BOTotal Q e o G x v →
            am_mul Q e o l v y → am_mul Q e o x x s → Box Q e o y s)) ∧
  ∀ s m n g k, rc_count Q e o s → rc_count Q e o m → ¬ SameRow Q m o →
    rc_count Q e o n → ¬ SameRow Q n o → rc_count Q e o g →
    rc_count Q e o k → ¬ SameRow Q k o →
    ∃ a u, rc_count Q e o a ∧ rc_count Q e o u ∧ ¬ SameRow Q u o ∧
      (∀ z, CongruentCount Q e o u z a → CongruentCount Q e o k z g) ∧
      BOpRun Q e o (BUCoeff Q e o A B h) s m n a u

theorem bcv_result (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BCvResult Q e o K L := by
  refine ⟨bop_result w kc lc,?_⟩
  intro A B hA hB h mask nh
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := bu_data w (bu_law w hA hB hh)
  constructor
  · intro i G path
    have data := (bo_layer w src path).2
    have same := bo_replace w src src
      (fun n _ _ hn nn => src.2.2 n n _ _ hn nn am_refl) path am_refl
    have small := bcv_first w hA hB mask nh path
    exact ⟨small,bcv_linear w hA hB mask nh path,bcv_slice w hA hB mask nh path,
      same.trans (bcv_gaps w data small),same.trans (bcv_class w data small)⟩
  intro s m n g k hs hm nm hn nn hg hk nk
  exact bop_run w src (fun _ _ path _ => bcv_slice w hA hB mask nh path)
    hg hk nk hm nm hn nn hs

/-- The locked input. Record the result only after constructing it. -/
theorem bcv_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BCvResult Q e o K L ∧ hs_member K L (BCvResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bcv_result w kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BCvResult
#print axioms bcv_result
#print axioms bcv_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

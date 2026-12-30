import BPgMarks
import BPgForced
import BPgRecover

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

/-- A common prime increment for every short equation. All quantified
    layers below start from the given coefficient. The larger complement
    decrease is necessary when two different positive depths fade. -/
def BPgResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BHqResult Q e o K L ∧
  (∀ t k, rc_count Q e o t → ¬ SameRow Q t o → rc_count Q e o k →
    ∃ b, rc_count Q e o b ∧ ∀ n x u v, rc_count Q e o n → Within Q e o b n →
      BOTotal Q e o (BODiv Q e o (BPgUnit Q e o t)) n x →
      am_mul Q e o n n u → am_mul Q e o k u v → Within Q e o v x) ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      ∀ E J, Whole Q e o E → Whole Q e o J →
      ∀ g j H t, BUMask Q e o E J g → BORepeat Q e o (BUCoeff Q e o E J g) j H →
        rc_count Q e o t →
        (BOAgree Q e o (BPgRest Q e o t G) (BPgRest Q e o t H) ↔
          SameRow Q i j ∧ BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o E J g))) ∧
    ∀ i j G H, BORepeat Q e o (BUCoeff Q e o A B h) i G → BORepeat Q e o G j H →
    (∀ k F I, IntrinsicSum Q i j k → BVList Q e o A B i F → BVList Q e o A B k I →
      ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ ∀ p, BPgPrime Q e o t p →
        ∃ a b x y, BVTally Q e o A B p F a ∧ BVTally Q e o A B p I b ∧
          BGdJump Q e o (BOTotal Q e o G) p x ∧ BGdJump Q e o (BOTotal Q e o H) p y ∧
          IntrinsicSum Q b j a ∧ IntrinsicSum Q x j y) ∧
    ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
    (∀ n x y u v a c, rc_count Q e o n →
      BOTotal Q e o (BODiv Q e o G) n x → BOTotal Q e o (BODiv Q e o H) n y →
      BPgRest Q e o t G n u → BPgRest Q e o t H n v →
      BOTotal Q e o (BODiv Q e o (BPgUnit Q e o t)) n a → am_mul Q e o j a c →
      ∃ d s, IntrinsicSum Q x c d ∧ IntrinsicSum Q d v s ∧ IntrinsicSum Q y u s) ∧
    (∀ l m, IntrinsicSum Q i e l → IntrinsicSum Q l j m → ¬ SameRow Q j o →
      BOFades Q e o (BUCoeff Q e o A B h) l → BOFades Q e o (BUCoeff Q e o A B h) m →
      ∀ k, rc_count Q e o k → ∃ b, rc_count Q e o b ∧
      ∀ n r s u z p, rc_count Q e o n → Within Q e o b n →
        BPgRest Q e o t G n r → BPgRest Q e o t H n s →
        am_mul Q e o n n u → am_mul Q e o k u z → IntrinsicSum Q s z p →
        Within Q e o p r)

theorem bpg_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BPgResult Q e o K L := by
  refine ⟨bhq_result w sol ee kc lc,fun _ _ ht nt hk => bpg_growth w ht nt hk,?_⟩
  intro A B hA hB h mask nh
  refine ⟨fun _ _ path _ _ hE hJ _ _ _ _ other right ht =>
    bpg_recover w hA hB mask nh path hE hJ other right ht,?_⟩
  intro i j G H path more
  have data := (bu_reading w hA hB mask).1
  have src := (bo_layer w data path).2
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have norm := bk_unit w one path
  refine ⟨fun _ _ _ ij => bpg_marks w hA hB mask nh path more ij,?_⟩
  intro t ht nt
  refine ⟨fun _ _ _ _ _ _ _ hn => bpg_balance w src norm more ht hn,?_⟩
  intro l m il lj nj thin next k hk
  have refl : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o A B h) :=
    fun x _ _ hx nx => data.2.2 x x _ _ hx nx am_refl
  obtain ⟨d,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  have first := bo_more path il
  have last := bo_more (bsp_join w path more ij) (bp_swap w il lj ij)
  exact bpg_forced w src norm more nj ht nt
    ((bo_replace w data data refl first am_refl).mp thin)
    ((bo_replace w data data refl last am_refl).mp next) hk

/-- The locked input. Record the result only after constructing it. -/
theorem bpg_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BPgResult Q e o K L ∧ hs_member K L (BPgResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bpg_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BPgResult
#print axioms bpg_result
#print axioms bpg_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

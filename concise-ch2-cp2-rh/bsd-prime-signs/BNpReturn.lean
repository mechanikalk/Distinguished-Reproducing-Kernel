import BNpLink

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

/-- The finite identity uses every original layer. A strictly later
    fading layer forces unbounded negative prime-power charges on each earlier
    layer after each finite cut. The same fixed selection at the later
    depth can be tested on just the contributing grids. This does not
    supply such a selection or prove the growth test. -/
def BNpResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BGdResult Q e o K L ∧ ∃ f,
  ∀ A B, Whole Q e o A → Whole Q e o B →
    ∀ h, BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    (∀ t n l s, rc_count Q e o t → ¬ SameRow Q t o →
      rc_count Q e o n → ¬ SameRow Q n o → rc_count Q e o l → BACovers Q e o n l →
      BOScan Q e o (BSpSlice Q e o (BSpRough Q e o t G) l) o n s →
      ∃ u v p b c z, BOScan Q e o (BNpPart Q e o (BSpRough Q e o t G) l) o n u ∧
        BOScan Q e o (BACharge Q e o (BNpOnly Q e o (BSpRough Q e o t G)) l) o n v ∧
        Within Q e o l u ∧ am_mul Q e o l u p ∧ am_mul Q e o l s b ∧
        IntrinsicSum Q b c p ∧ am_mul Q e o u v z ∧ Within Q e o c z) ∧
    ∀ j k, rc_count Q e o j → ¬ SameRow Q j o → IntrinsicSum Q i j k →
      BOFades Q e o (BUCoeff Q e o A B h) k →
      (∀ t, rc_count Q e o t → ¬ SameRow Q t o →
        BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o t G)) ∧
        ∀ a, IntrinsicSum Q e e a → ∀ b, rc_count Q e o b → ¬ SameRow Q b o →
          ∃ n, BAInterval Q e o (BNpOnly Q e o (BSpRough Q e o t G)) a b n) ∧
      ∀ H, BORepeat Q e o (BUCoeff Q e o A B h) k H → ∀ C F,
        (BVPick Q e o A B k C F ↔
          ∃ t, rc_count Q e o t ∧ ¬ SameRow Q t o ∧
            ∀ d x, BNpOnly Q e o (BSpRough Q e o t G) d x → Smaller Q e o x o →
              ∃ p r, CountPrime Q e o p ∧ ¬ CountDvd Q e o p t ∧
                rpow_at Q e o p r d ∧ ¬ SameRow Q r o ∧ G d x ∧
                BSpSame Q e o (BUCoeff Q e o A B h) i p ∧
                (∃ u v, BGdPins Q e o f K L A B p u v) ∧
                BSpColumn Q e o A B h k F H p ∧
                BGdTest Q e o f K L A B p (BOTotal Q e o H) C F)

theorem bnp_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BNpResult Q e o K L := by
  refine ⟨bgd_result w sol ee kc lc,f,?_⟩
  intro A B hA hB h mask nh i G path
  obtain ⟨hh,⟨q,pair,_,_⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have src := bu_data w (bu_law w hA hB hh)
  have data := (bo_layer w src path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have fac := bsp_factor w hA hB hh path
  refine ⟨fun _ _ _ _ => bnp_balance w data one fac,?_⟩
  intro j k hj nj ij fade
  have later := (bsp_split w src path hj ij).mp fade
  have low : ∀ a, IntrinsicSum Q e e a → ∀ u, rc_count Q e o u → ¬ SameRow Q u o →
      BSpLow Q e o (BSpRough Q e o u G) a := by
    intro a two u hu nu
    exact bsp_low w (bsp_rough_data w data hu nu) (bsp_rough_one w hu nu one)
      nj (bsp_layer w hA hB mask path later hu nu)
      (rc_succ (count_one w) two) (ri_two_live w two)
  have mass := fun t ht nt => (bnp_tail w data one fac pair (low q pair) (t := t) ht nt).2
  exact ⟨fun _ ht nt => ⟨mass _ ht nt,fun a two =>
      (bnp_tail w data one fac two (low a two) ht nt).1⟩,
    fun _ H _ _ => bnp_link w sol ee kc lc hA hB mask nh path H mass⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bnp_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BNpResult Q e o K L ∧ hs_member K L (BNpResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bnp_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BNpResult
#print axioms bnp_result
#print axioms bnp_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BXdMove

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
variable {E₀ : X → Prop}

/-- Both comparisons use the very same penultimate row. At the first
    dense period the supported reading detects the length of the chain.
    On a matching chain the opposite reading is equivalent to the test
    with one successful period per endpoint. -/
def BXdResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BMcResult Q e o K L ∧
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ l G j, BORepeat Q e o (BUCoeff Q e o A B h) l G → IntrinsicSum Q l e j →
    (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BXdAll Q e o G) ∧
    (BOFades Q e o (BUCoeff Q e o A B h) j ↔ BXdSome Q e o G) ∧
    (∀ p, CountPrime Q e o p → CountDvd Q e o p h →
      ∀ I, BORepeat Q e o (BSpCut Q e o p (BODiv Q e o (BUCoeff Q e o A B h))) l I →
        BOAgree Q e o (BDsPass Q e o (BSpRough Q e o p (BAOnes Q e)) G) I ∧
        ∀ n u v, BOTotal Q e o (BDsPass Q e o (BSpRough Q e o p (BAOnes Q e)) G) n u →
          BOTotal Q e o I n v → SameRow Q u v) ∧
    (∀ t m, rc_count Q e o t → ¬ SameRow Q t o →
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m →
      BGePair Q e o t m G ∧ (¬ SameRow Q t e → BXdDense Q e o t m →
        (BOFades Q e o (BUCoeff Q e o A B h) j ↔
          BOThin Q e o (BDsPass Q e o (BSpRough Q e o t (BAOnes Q e)) G)))) ∧
    ∀ m t, IntrinsicSum Q e e m → IntrinsicSum Q m e t →
      CountDvd Q e o t h ∧ BXdDense Q e o t m ∧
      (BOFades Q e o (BUCoeff Q e o A B h) j ↔
        BOFades Q e o (BSpCut Q e o t (BODiv Q e o (BUCoeff Q e o A B h))) l) ∧
      ((∃ i C p q c, BSrMeasure Q e o A B t m e e i C p q c ∧
        BGeRead Q e o (BFsInside Q e o t) G p q) ↔ BUIndependent Q e o A B j) ∧
      ∀ i C p q c, BSrMeasure Q e o A B t m e e i C p q c →
        BGeRead Q e o (BFsInside Q e o t) G p q →
        SameRow Q i j ∧ BUChain Q e o A B i C ∧
        (BGeRead Q e o (fun n => ¬ BFsInside Q e o t n) G c q ↔ BXdSome Q e o G)

theorem bxd_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BXdResult Q e o K L := by
  refine ⟨bmc_result w sol ee kc lc,?_⟩
  intro A B h hA hB mask nh l G j path lj
  have data := (bu_reading w hA hB mask).1
  obtain ⟨all,some⟩ := bxd_layer w data path lj
  refine ⟨all,some,fun _ hp ph _ other => bxd_identify w hA hB mask path hp ph other,?_,?_⟩
  · intro t m ht nt base
    refine ⟨bge_supply w hA hB mask path ht nt base,?_⟩
    intro ne dense
    exact (bfs_thin w data (bo_more path lj)).trans
      (bxd_fixed w (bo_layer w data path).2 ht nt ne base dense)
  intro m t two three
  have hp := count_prime_three w two three
  have he := count_one w
  have ne := am_one_live w
  obtain ⟨base,rate⟩ := bsr_unit w hA hB mask two three
  have lt : Smaller Q e o m t := ⟨e,he,ne,three⟩
  have diff : ¬ SameRow Q m e := fun me =>
    ne (rc_injective w two (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1) me)
  have th := bsr_three w hA hB mask two three
  have dense := (bxd_three w two three).2
  have fixed := bxd_fixed w (bo_layer w data path).2 hp.1 hp.2.1 hp.2.2.1 base dense
  have cut := bsp_cut_data w (bo_repeat_data w data) hp
  obtain ⟨I,other⟩ := bo_supply (F := BSpCut Q e o t (BODiv Q e o (BUCoeff Q e o A B h)))
    (bo_layer w data path).1
  have match' := (bxd_identify w hA hB mask path hp th other).1
  have left := bds_data w (bsp_rough_data w (ba_ones w) hp.1 hp.2.1) (bo_layer w data path).2
  have right := (bo_layer w cut other).2
  have same : BOThin Q e o (BDsPass Q e o (BSpRough Q e o t (BAOnes Q e)) G) ↔
      BOThin Q e o I := by
    have eq := (bo_sum_iff w (bo_sum_data w left) (bo_sum_data w right)).mpr
      ((bo_sum_iff w left right).mpr match')
    exact ⟨bo_thin w left eq,bo_thin w right (fun n v u hn nn nv nu =>
      am_rev (eq n u v hn nn nu nv))⟩
  have law := ((bfs_thin w data (bo_more path lj)).trans fixed).trans
    (same.trans (bfs_thin w cut other).symm)
  refine ⟨th,dense,law,
    (bsr_match w hA hB mask nh (rc_succ he two) (ri_two_live w two) diff three base lt
      he ne he ne rate path lj).1,?_⟩
  intro i C p q c measure here
  obtain ⟨chain,test,pair⟩ := bsr_decide w hA hB mask hp.1 hp.2.1 base lt he ne he ne
    rate measure path lj
  have ij := test.mp here
  exact ⟨ij,chain,fun rest => some.mp (pair.mp ⟨here,rest⟩).2,
    fun ok => (pair.mpr ⟨ij,some.mpr ok⟩).2⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bxd_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BXdResult Q e o K L ∧ hs_member K L (BXdResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bxd_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BXdResult
#print axioms bxd_result
#print axioms bxd_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

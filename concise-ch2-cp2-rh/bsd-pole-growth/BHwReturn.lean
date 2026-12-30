import BHwPeaks
import BHwFactors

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

/-- Compare the full and remaining grids from the same equation.
    The change is independent of the layer and detects the first
    direction. The last two implications explicitly assume fading. -/
def BHwResult (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  BZkResult Q e o K L ∧
  ∃ d, IntrinsicSum Q e e d ∧ CountPrime Q e o d ∧
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    BOData Q e o (BHwLoss Q e o A B h d) ∧
    (∀ k, BUIndependent Q e o A B k → ¬ SameRow Q k o → BHwGap Q e o A B h d) ∧
    ∀ i, rc_count Q e o i →
      (∃ G j, BORepeat Q e o (BUCoeff Q e o A B h) i G ∧ IntrinsicSum Q i e j) ∧
      ∀ G j, BORepeat Q e o (BUCoeff Q e o A B h) i G → IntrinsicSum Q i e j →
      BOData Q e o (BHwCut Q e o A B h d i G) ∧
      (∀ n x y v, rc_count Q e o n →
        BOTotal Q e o (BODiv Q e o G) n x →
        BOTotal Q e o (BODiv Q e o (BHwCut Q e o A B h d i G)) n y →
        BOTotal Q e o (BODiv Q e o (BHwLoss Q e o A B h d)) n v →
        IntrinsicSum Q x v y ∧ rc_count Q e o v) ∧
      (∀ E J g k H, Whole Q e o E → Whole Q e o J → BUMask Q e o E J g →
        BORepeat Q e o (BUCoeff Q e o E J g) k H →
        (BOAgree Q e o (BHwCut Q e o A B h d i G) H ↔
          SameRow Q i k ∧ BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o E J g) ∧
          BOAgree Q e o G H ∧ ¬ BUIndependent Q e o A B e)) ∧
      (∀ p k q z l y v u t, CountPrime Q e o p → rc_count Q e o k →
        ¬ CountDvd Q e o p k → am_mul Q e o p k q →
        BHwCut Q e o A B h d i G p z → BHwLoss Q e o A B h d p l →
        G k y → G q v → am_mul Q e o l y u → am_mul Q e o z y t → IntrinsicSum Q v u t) ∧
      (BUIndependent Q e o A B e ↔
        ∃ p k q z y v, CountPrime Q e o p ∧ rc_count Q e o k ∧
          ¬ CountDvd Q e o p k ∧ am_mul Q e o p k q ∧
          BHwCut Q e o A B h d i G p z ∧
          G k y ∧ BHwCut Q e o A B h d i G k y ∧
          G q v ∧ BHwCut Q e o A B h d i G q v ∧ ¬ am_mul Q e o z y v) ∧
      (BBFactors Q e o (BHwCut Q e o A B h d i G) ↔ ¬ BUIndependent Q e o A B e) ∧
      (BUIndependent Q e o A B e ↔ BHwGap Q e o A B h d) ∧
      (BUIndependent Q e o A B e ↔ ∃ n x y, rc_count Q e o n ∧
        BOTotal Q e o (BODiv Q e o G) n x ∧
        BOTotal Q e o (BODiv Q e o (BHwCut Q e o A B h d i G)) n y ∧ ¬ SameRow Q x y) ∧
      (∀ l, Within Q e o j l → BOFades Q e o (BUCoeff Q e o A B h) l →
        (BUIndependent Q e o A B e ↔ BHwPeaks Q e o h G (BHwCut Q e o A B h d i G)) ∧
        (BHwHigh Q e o h (BHwCut Q e o A B h d i G) → BUIndependent Q e o A B e)) ∧
      (BOFades Q e o (BUCoeff Q e o A B h) j →
        (BUIndependent Q e o A B e ↔ BHwHigh Q e o h (BHwCut Q e o A B h d i G)))

theorem bhw_result (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    BHwResult Q e o K L := by
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have prime : CountPrime Q e o d :=
    ⟨rc_succ (count_one w) two,ri_two_live w two,fun ne => am_one_live w (rc_injective w two oe ne),
      fun _ _ ha hb => factor_two w ha hb two⟩
  refine ⟨bzk_result w sol ee kc lc,d,two,prime,?_⟩
  intro A B h hA hB mask nh
  refine ⟨bhw_data w hA hB mask nh prime,
    fun _ ind nk => bhw_gap w hA hB mask nh two prime (bhw_earlier w ind nk),?_⟩
  intro i hi
  obtain ⟨G,path⟩ := (bu_reading w hA hB mask).2.2.1 i hi
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  refine ⟨⟨G,j,path,ij⟩,?_⟩
  intro I l other il
  have pair := bhw_rank w hA hB mask nh two prime other
  refine ⟨(bhw_rows w hA hB mask nh prime other).1,fun _ _ _ _ =>
    bhw_split w hA hB mask nh prime other,fun _ _ _ _ _ =>
      bhw_rigid w hA hB mask nh two prime other,
    fun _ _ _ _ _ _ _ _ _ => bhw_cross w hA hB mask nh prime other,
    bhw_product w hA hB mask nh two prime other,bhw_factors w hA hB mask nh two prime other,
    pair.1,pair.2,
    fun _ => bhw_peaks w hA hB mask nh two prime other il,?_⟩
  intro fade
  have ll : Within Q e o l l := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  have thin := (bfs_thin w (bu_reading w hA hB mask).1 (bo_more other il)).mp fade
  exact ⟨bhw_high w hA hB mask nh two prime other thin,
    (bhw_peaks w hA hB mask nh two prime other il ll fade).2⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bhw_return (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BHwResult Q e o K L ∧ hs_member K L (BHwResult Q e o K L) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bhw_result w sol ee kc lc
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof⟩

#print axioms BHwResult
#print axioms bhw_result
#print axioms bhw_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

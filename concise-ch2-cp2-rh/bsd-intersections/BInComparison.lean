import BInGrid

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
variable {F G H I V : X → X → Prop} {A B E J N R S T U W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- The arithmetic comparison uses a list of signed poles. It has
    no access to the order in which the poles were obtained. -/
def BInComparison (Q : X → X → Prop) (e o n A B h j t : X) (V : X → X → Prop) : Prop :=
    (∃ d, am_mul Q e o t t d ∧ ∀ x y, V x y → BPoRatio Q e o A B n x d) ∧
    BCuOutput Q e o A B h t V ∧
    (∀ U, BInStack Q e o (BUCoeff Q e o A B h) j U →
      BInFirst Q e o (BOTotal Q e o U) t) ∧
    ∀ i, rc_count Q e o i → IntrinsicSum Q i e j →
      ∃ r G, rpow_at Q e o n i r ∧ IntrinsicSum Q r r t ∧
        BInStack Q e o (BUCoeff Q e o A B h) i G ∧
        BInRead Q e o n i j (BUCoeff Q e o A B h) G ∧
        BVOutside Q e o (BInGrid Q e o A B h j r t V G)

theorem bin_comparison (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (cube : BCuList Q e o A B s V) (st : IntrinsicSum Q s e t)
    (pow : rpow_at Q e o n j t) (poles : ∀ x y, V x y → BPoFamily Q e o A B n n x) :
    BInComparison Q e o n A B h j t V := by
  have ht := (tally_input w ((multiplicity_power w prime pow n).1 am_refl)).1
  obtain ⟨d,_,tt⟩ := cd_mul w ht ht
  obtain ⟨q,_,nn⟩ := cd_mul w prime.1 prime.1
  have sq := (rpow_product w nn pow pow).mpr tt
  have output := bcu_output w hA hB mask nh cube st
  have data := (bu_reading w hA hB mask).1
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  refine ⟨⟨d,tt,fun x y hit => bpo_ratio w two prime nn hA hB (poles x y hit) sq⟩,output,
    fun _ path => (bin_threshold w two prime data one path pow).2,?_⟩
  intro i hi ij
  obtain ⟨r,_,ir,_⟩ := rpow_total w (cd_axis w prime.1) hi
  have hr := (tally_input w ((multiplicity_power w prime ir n).1 am_refl)).1
  obtain ⟨v,_,nr⟩ := cd_mul w prime.1 hr
  have vt := rpow_unique w (rpow_succ ir ij nr) pow
  have rt := (ri_double w two).mp (am_move w nr am_refl am_refl vt)
  obtain ⟨G,path⟩ := bin_supply (F:=BUCoeff Q e o A B h) hi
  have fac := bsp_factor_base w (bu_law w hA hB ((bu_mask w hA hB).2 h mask).1)
  have read := bin_read w two prime data one fac path ij
  obtain ⟨_,g,_,_,_,hg,ng,all,_⟩ := output
  exact ⟨r,G,ir,rt,path,read,g,hg,ng,fun p hp pg =>
    bin_grid w two prime hA hB mask ir hp (all p hp pg) pow
      (bin_threshold w two prime data one (bin_more path ij) pow).1 read⟩

#print axioms BInComparison
#print axioms bin_comparison
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

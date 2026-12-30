import BSlSlice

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- One nonzero entry, all further restrictions on the cofactor.
    The readings at the two endpoints are exact, including their signs.
    All conclusions return to the original coefficient and mask. -/
def BSlActive (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (i d a : X) : Prop :=
  rc_count Q e o d ∧ ¬ SameRow Q d o ∧ G d a ∧ ¬ SameRow Q a o ∧
  ∀ t, rc_count Q e o t → ¬ SameRow Q t o → CountDvd Q e o d t →
    BOData Q e o (BSlSlice Q e o d t G) ∧
    (∀ n r x N u v, rc_count Q e o n → rc_count Q e o r → IntrinsicSum Q r e d →
      am_mul Q e o d n x → IntrinsicSum Q x r N →
      BOTotal Q e o (BSpRough Q e o t G) n u →
      BOTotal Q e o (BSlSlice Q e o d t G) N v →
        ∃ z, am_mul Q e o d u z ∧ am_mul Q e o a z v) ∧
    (∀ j k, rc_count Q e o j → IntrinsicSum Q i j k →
      (BOFades Q e o (BSlSlice Q e o d t G) j ↔ BOFades Q e o F k)) ∧
    ∀ l, IntrinsicSum Q i e l → BOFades Q e o F l →
      BDsFar Q e o (BSlSlice Q e o d t G) ∧
        (BDsSide Q e o (BSlSlice Q e o d t G) → BOFades Q e o F i)

theorem bsl_active (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (da : G d a) (na : ¬ SameRow Q a o) :
    BSlActive Q e o (BUCoeff Q e o A B h) G i d a := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := bu_data w (bu_law w hA hB hh)
  have data := (bo_layer w src path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  have fac := bsp_factor w hA hB hh path
  refine ⟨hd,nd,da,na,?_⟩
  intro t ht nt dt
  have dst := bsl_data w data hd nd ht nt
  have transfer : ∀ j k, rc_count Q e o j → IntrinsicSum Q i j k →
      (BOFades Q e o (BSlSlice Q e o d t G) j ↔ BOFades Q e o (BUCoeff Q e o A B h) k) :=
    fun _ _ hj ij => (bsl_test w hA hB mask path hd nd ht nt dt da na hj).trans
      (bsp_split w src path hj ij).symm
  refine ⟨dst,fun _ _ _ _ _ _ => bsl_read w data one fac hd nd ht nt dt da,transfer,?_⟩
  intro l il fade
  have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have thin := (bo_replace w dst dst (fun n _ _ hn nn => dst.2.2 n n _ _ hn nn am_refl)
    (bo_more (bo_begin am_refl) step) am_refl).mp ((transfer e l (count_one w) il).mpr fade)
  have swing := bds_swing w dst thin
  exact ⟨bds_far w dst swing,fun side =>
    (transfer o i (rc_null am_refl) ((rc_add_zero w am_refl).mpr am_refl)).mp
      ⟨_,bo_begin am_refl,bds_down w dst swing side⟩⟩

#print axioms BSlActive
#print axioms bsl_active
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

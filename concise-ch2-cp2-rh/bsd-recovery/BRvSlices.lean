import BRvScale
import BRvRead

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

/-- Each fixed signed multiplier has its own witness. -/
def BRvCross (Q : X → X → Prop) (e o : X) (R U : X → X → Prop) : Prop :=
  ∀ a, Whole Q e o a →
    ∃ n u v b, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ BOTotal Q e o R n u ∧
      BOTotal Q e o U n v ∧ am_mul Q e o a u b ∧ Smaller Q e o v b

theorem brv_crossing (w : rw_marked Q e o f M D P)
    (left : BOData Q e o R) (right : BOData Q e o U)
    (blank : R e o) (one : U e e)
    (low : BRvRead Q e o i F R) (high : BRvRead Q e o i F U)
    (il : IntrinsicSum Q i e l)
    (now : BOFades Q e o F i) (more : BOFades Q e o F l) : BRvCross Q e o R U := by
  have hit := cd_zero w (count_one w) (show SameRow Q o o from am_refl)
  have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have start : ∀ H : X → X → Prop, H e o → BOScan Q e o H o e o :=
    fun _ eo => bo_next (rc_null am_refl) (bo_start am_refl am_refl) step
      (.inl ⟨hit,o,eo,(rc_add_zero w am_refl).mpr am_refl⟩)
  intro a ha
  exact brv_cross w left right (low.1.mpr now) ((low.2.2.2 l il).1.mpr more)
    (bcn_adjacent w right (high.1.mpr now) ((high.2.2.2 l il).1.mpr more))
    ha (count_one w) (am_one_live w) (start _ (start _ blank))
    (bo_initial w hit (bo_initial w hit one))
    (am_zero_right w (am_star_axis w (whole_real w ha))) (fun oe => am_one_live w (am_rev oe))

/-- At the same mask t, compare every non-unit active pattern with the
    slice omitting all primes in t. The latter starts at one. -/
theorem brv_slices (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (da : G d a) (na : ¬ SameRow Q a o)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (dt : CountDvd Q e o d t) :
    BRvRead Q e o i (BUCoeff Q e o A B h) (BSlSlice Q e o d t G) ∧
    (¬ SameRow Q d e → ∀ l, IntrinsicSum Q i e l → BOFades Q e o (BUCoeff Q e o A B h) i →
      BOFades Q e o (BUCoeff Q e o A B h) l →
      BRvCross Q e o (BSlSlice Q e o d t G) (BSlSlice Q e o e t G)) := by
  have lo := bsl_active w hA hB mask path hd nd da na
  have read := brv_slice w lo ht nt dt
  refine ⟨read,?_⟩
  intro ne l il
  have one := bk_unit w (bu_start am_refl am_refl) path
  have high := bsl_active w hA hB mask path (count_one w) (am_one_live w) one (am_one_live w)
  have et : CountDvd Q e o e t := ⟨t,ht,am_one_left⟩
  exact brv_crossing w (lo.2.2.2.2 t ht nt dt).1 (high.2.2.2.2 t ht nt et).1
    (.inr ⟨fun ⟨_,hx,dx⟩ => ne (factor_one w hd hx dx).1,am_refl⟩)
    (bsl_seed w (count_one w) one t) read (brv_slice w high ht nt et) il

/-- The same comparison holds for the actual aligned difference with
    its signed multiplicity. The previous depth must be positive. -/
theorem brv_difference (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (pow : rpow_at Q e o n s d) (nt : am_mul Q e o n d t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i H) (il : IntrinsicSum Q i e l)
    (ni : ¬ SameRow Q i o) :
    BRvRead Q e o l (BUCoeff Q e o A B h) (BMoGap Q e o n d t (BODiv Q e o H)) ∧
    ∀ j, IntrinsicSum Q l e j → BOFades Q e o (BUCoeff Q e o A B h) l →
      BOFades Q e o (BUCoeff Q e o A B h) j →
      BRvCross Q e o (BMoGap Q e o n d t (BODiv Q e o H))
        (BSlSlice Q e o e t (BODiv Q e o H)) := by
  have base := bmo_read w two prime hA hB mask pow nt path il
  have lo := brv_gap w base ni
  refine ⟨lo,?_⟩
  intro j lj
  have hd := bmo_count w prime.1 pow
  have ht := count_mul w prime.1 hd nt
  have live := aq_live w nt (ri_two_live w two) (bmo_live w (ri_two_live w two) pow)
  have miss : ¬ CountDvd Q e o n e := fun ⟨_,hx,nx⟩ => prime.2.2.1 (factor_one w prime.1 hx nx).1
  have blank : BMoGap Q e o n d t (BODiv Q e o H) e o :=
    ⟨o,o,.inr ⟨miss,am_refl⟩,.inr ⟨fun te => miss (cd_trans w ⟨d,hd,nt⟩ te),am_refl⟩,
      (rc_add_zero w am_refl).mpr am_refl⟩
  have one := bk_unit w (bu_start am_refl am_refl) (bo_more path il)
  have high := bsl_active w hA hB mask (bo_more path il)
    (count_one w) (am_one_live w) one (am_one_live w)
  have et : CountDvd Q e o e t := ⟨t,ht,am_one_left⟩
  exact brv_crossing w base.1 (high.2.2.2.2 t ht live et).1 blank
    (bsl_seed w (count_one w) one t) lo (brv_slice w high ht live et) lj

#print axioms BRvCross
#print axioms brv_crossing
#print axioms brv_slices
#print axioms brv_difference
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

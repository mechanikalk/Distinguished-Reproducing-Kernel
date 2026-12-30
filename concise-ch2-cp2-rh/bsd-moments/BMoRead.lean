import BMoGap
import BMoLaw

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

/-- H is the input to the last divisor pass, G is its output.
    The gap is defined solely by the two adjacent slices of G. -/
def BMoRead (Q : X → X → Prop) (e o n d t i l : X) (F H G : X → X → Prop) : Prop :=
  BOData Q e o (BMoGap Q e o n d t G) ∧ BMoLaw Q e o (BMoGap Q e o n d t G) ∧
  ∃ u, H t u ∧ rc_count Q e o u ∧ (SameRow Q u o ↔ SameRow Q i o) ∧
    (SameRow Q d e → SameRow Q u i) ∧
    (∀ y, BMoGap Q e o n d t G t y → SameRow Q y u) ∧
    (∀ m x y, rc_count Q e o m → ¬ SameRow Q m o →
      BKStride Q e o (BSpRough Q e o t G) t m x → BMoGap Q e o n d t G m y →
      am_mul Q e o u x y) ∧
    (∀ N x y, BKAt Q e o (BSpRough Q e o t G) N t x →
      BOTotal Q e o (BMoGap Q e o n d t G) N y → am_mul Q e o u x y) ∧
    (SameRow Q i o → ∀ m y, rc_count Q e o m → ¬ SameRow Q m o →
      BMoGap Q e o n d t G m y → SameRow Q y o) ∧
    (¬ SameRow Q i o → ∀ j k, rc_count Q e o j → IntrinsicSum Q l j k →
      (BOFades Q e o (BMoGap Q e o n d t G) j ↔ BOFades Q e o F k))

theorem bmo_read (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (pow : rpow_at Q e o n s d) (nt : am_mul Q e o n d t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i H) (il : IntrinsicSum Q i e l) :
    BMoRead Q e o n d t i l (BUCoeff Q e o A B h) H (BODiv Q e o H) := by
  have src := (bu_reading w hA hB mask).1
  have old := (bo_layer w src path).2
  have data := bo_repeat_data w old
  have full := bo_more path il
  have one := bk_unit w (bu_start am_refl am_refl) full
  obtain ⟨hh,⟨_,two',_,div⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have fac := bsp_factor w hA hB hh full
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w prime pow n).1 am_refl)
  have ht := count_mul w prime.1 hd nt
  have live := aq_live w nt prime.2.1 nd
  have dst := bmo_gap_data w data prime.1 prime.2.1 hd nd nt
  obtain ⟨u,tu⟩ := old.1 t ht live
  have omitted := cd_move w div ((an_group w).single two' two) am_refl
  have unit : SameRow Q d e → SameRow Q u i := by
    intro de
    have tn := am_congr w nt (am_one_right w (cd_axis w prime.1)) am_refl de
    obtain ⟨a,na⟩ := src.1 n prime.1 prime.2.1
    obtain ⟨b,nb⟩ := old.1 n prime.1 prime.2.1
    have ao := bu_omit w (bu_law w hA hB hh) prime omitted (cd_self w prime.1) na
    have ab := bo_prime w src (bu_start am_refl am_refl) path prime na nb
    exact am_trans (old.2.2 t n u b ht live tn tu nb)
      (am_rev ((rc_add_zero w ao).mp (an_swap w ab)))
  have start : SameRow Q i o → SameRow Q u o := by
    intro io
    have cmp := (bo_layers w src src path (bo_begin (n:=o) am_refl) io).mpr
      (fun x _ _ hx nx => src.2.2 x x _ _ hx nx am_refl)
    obtain ⟨v,tv⟩ := src.1 t ht live
    exact am_trans (cmp t u v ht live tu tv)
      (bu_omit w (bu_law w hA hB hh) prime omitted
        ⟨d,hd,nt⟩ tv)
  have pos : ¬ SameRow Q i o → rc_count Q e o u ∧ ¬ SameRow Q u o := by
    intro ni
    obtain ⟨j,sj⟩ := (an_group w).reversible.toProbeSum.total s e
    exact bpo_positive w hA hB mask two prime path ni (rpow_succ pow sj nt) tu
  have hu : rc_count Q e o u := by
    rcases hs_row_cases w i o with io|ni
    · exact rc_null (start io)
    exact (pos ni).1
  have eq : SameRow Q u o ↔ SameRow Q i o := by
    refine ⟨?_,start⟩
    intro uo
    rcases hs_row_cases w i o with io|ni
    · exact io
    exact ((pos ni).2 uo).elim
  have rel : ∀ m x y, rc_count Q e o m → ¬ SameRow Q m o →
      BKStride Q e o (BSpRough Q e o t (BODiv Q e o H)) t m x →
      BMoGap Q e o n d t (BODiv Q e o H) m y → am_mul Q e o u x y :=
    fun _ _ _ => bmo_value w old one fac prime pow nt tu
  have rough := bsp_rough_data w data ht live
  refine ⟨dst,bmo_law w dst,u,tu,hu,eq,unit,?_,rel,fun _ _ _ => bsl_total w dst (cd_axis w hu) rel,?_,?_⟩
  · intro y got
    have atT := rel t e y ht live (.inl ⟨e,count_one w,am_one_right w (cd_axis w ht),
      bsp_rough_one w ht live one⟩) got
    exact am_congr w atT (am_one_right w (cd_axis w hu)) am_refl am_refl
  · intro io m y hm nm got
    obtain ⟨x,mx⟩ := (bk_stride w rough ht live).1 m hm nm
    exact (am_zero w (rel m x y hm nm mx got)).mpr (.inl (start io))
  intro ni j k hj lj
  exact (bsl_copy w rough dst ht live (.inl hu) (pos ni).2 rel hj).trans
    ((bsl_layer w hA hB mask full ht live).trans (bsp_split w src full hj lj).symm)

#print axioms BMoRead
#print axioms bmo_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

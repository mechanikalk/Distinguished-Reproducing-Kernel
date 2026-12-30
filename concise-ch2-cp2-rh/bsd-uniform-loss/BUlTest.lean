import BUlBand
import BUlLarge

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

/-- At m = 4(h+1)x compare the actual signed total with n l x.
    If it falls short, a negative witness already occurs by m². -/
def BUlTest (Q : X → X → Prop) (e o A B h : X) : Prop :=
  ∀ s l x a b n m t c d u v r, IntrinsicSum Q h e s →
    rc_count Q e o l → rc_count Q e o x → ¬ SameRow Q x o →
    am_mul Q e o l l a → Within Q e o a x → IntrinsicSum Q x x b →
    am_mul Q e o s b n → IntrinsicSum Q n n m → am_mul Q e o m m t →
    am_mul Q e o l x c → am_mul Q e o n c d →
    BClLoss Q e o (BUCoeff Q e o A B h) m u v r →
    Within Q e o d v ∨
    ∃ j y, rc_count Q e o j ∧ ¬ SameRow Q j o ∧ Within Q e o j t ∧
      BUCoeff Q e o A B h j y ∧ Smaller Q e o y o ∧ BUlBand Q e o A B h o j

theorem bul_test (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) : BUlTest Q e o A B h := by
  intro s l x a b n m t c d u v r hs hl hx nx ll ax xx sb nn mm lx nc loss
  have hh := ((bu_mask w hA hB).2 h mask).1
  have data := (bu_reading w hA hB mask).1
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  obtain ⟨q,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have nq := ri_two_live w two
  have hn := count_mul w (rc_succ hh hs) (count_add w hx hx xx) sb
  have live := aq_live w sb (roc_live w hh hs) (aq_live w ((ri_double w two).mpr xx) nq nx)
  have hm := count_add w hn hn nn
  have nm := aq_live w ((ri_double w two).mpr nn) nq live
  have ht := count_mul w hm hm mm
  have nt := aq_live w mm nm nm
  obtain ⟨_,_,g,far⟩ := bcl_exact w data ht nt
  have test := bng_cut w data unit ht nt far
  rcases hs_row_cases w g o with go|ng
  · have pos : ∀ j y, rc_count Q e o j → ¬ SameRow Q j o → Within Q e o j t →
        BUCoeff Q e o A B h j y → rc_count Q e o y := by
      intro j y hj nj jt jy
      exact (bul_sign w (data.2.1 j y hj nj jy)).resolve_right
        (fun neg => test.mpr ⟨j,y,hj,nj,jt,jy,neg⟩ go)
    have zero : SameRow Q r o := by
      refine (hs_row_cases w r o).resolve_right ?_
      intro nr
      obtain ⟨j,y,hj,nj,jm,jy,neg⟩ := (bng_cut w data unit hm nm loss).mp nr
      exact test.mpr ⟨j,y,hj,nj,within_trans w jm (count_square_bound w hm mm),jy,neg⟩ go
    obtain ⟨_,first⟩ := bo_exists w (bmag_size_data w data) (rc_null am_refl) hn
    have du := (bul_large w hA hB mask nh hs hl hx ll ax xx sb nn mm lx nc pos first loss.1).2
    obtain ⟨z,hz,dz⟩ := du
    have vu := (rc_add_zero w zero).mp loss.2.2.2
    exact .inl ⟨z,hz,(ag_rows w am_refl am_refl (am_rev vu)).mp dz⟩
  obtain ⟨j,y,hj,nj,jt,jy,neg⟩ := test.mp ng
  exact .inr ⟨j,y,hj,nj,jt,jy,neg,bul_band w hA hB mask nh (bo_begin am_refl) hj nj jy neg⟩

#print axioms BUlTest
#print axioms bul_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

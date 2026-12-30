import BXdChange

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

/-- The finite initial segment has one common price. Use the divisor
    count to absorb it in one square, uniformly over all later periods. -/
theorem bxd_late (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : rc_count Q e o k) (hr : rc_count Q e o r)
    (late : BEAfter Q e o (BODiv Q e o F) k r) :
    ∃ b, rc_count Q e o b ∧ ∀ n t m x l u v z,
      rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      rc_count Q e o t → ¬ SameRow Q t o →
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m →
      am_mul Q e o m k x → rc_count Q e o l →
      (∀ a b c d, am_mul Q e o t r a → am_mul Q e o m r b →
        IntrinsicSum Q a t c → IntrinsicSum Q b l d → Within Q e o c d) →
      BOTotal Q e o (BODiv Q e o F) n u →
      BOTotal Q e o (BDsPass Q e o (BSpRough Q e o t (BAOnes Q e)) F) n v →
      IntrinsicSum Q v z u → BEBox Q e o x l n z := by
  obtain ⟨d,hd,tail⟩ := late
  obtain ⟨c,hc,early⟩ := bcr_finite w (bo_sum_data w (bo_repeat_data w data)) hk hd
  obtain ⟨b,hb,save⟩ := bxd_count w hc
  refine ⟨b,hb,?_⟩
  intro n t m x l u v z hn nn bn ht nt base mk hl ratio orig hit sub
  refine bxd_change w data hn nn ht nt base hk hr hc (count_one w) hl ?_ ?_ ?_ mk orig hit sub
  · intro i u hi ni _ read
    obtain ⟨j,hj,id'|di⟩ := rc_distance w hi hd
    · exact .inr (fun Y => early i u Y hi ⟨j,hj,id'⟩ read)
    exact .inl (tail i u hi ni ⟨j,hj,di⟩ read)
  · intro s cnt a b c q cs ma te qn
    have qt := am_congr w te (am_one_right w (cd_axis w ht)) am_refl am_refl
    exact save n t m s hn bn ht nt base cnt a b c cs ma (am_move w qn qt am_refl am_refl)
  intro a y b c d tr te mr ay bl
  have yt := am_congr w te (am_one_right w (cd_axis w ht)) am_refl am_refl
  exact ratio a b c d tr mr ((ag_rows w am_refl yt am_refl).mp ay) bl

theorem bxd_le (w : rw_marked Q e o f M D P) (ht : rc_count Q e o t)
    (nt : ¬ SameRow Q t o)
    (base : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m) : Within Q e o m t := by
  obtain ⟨v,seen⟩ := bo_exists w (ba_ones w) (rc_null am_refl) ht
  have full := ba_fold_move w seen (ba_triangle_scan w seen)
  refine bsz_scan_le w (bsp_rough_data w (ba_ones w) ht nt) (ba_ones w) ?_ base full
  rintro _ _ _ _ _ (⟨_,xo⟩|⟨_,xe⟩) ye
  · exact ⟨e,count_one w,an_swap w ((rc_add_zero w xo).mpr (am_rev ye))⟩
  exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans xe (am_rev ye))⟩

#print axioms bxd_late
#print axioms bxd_le
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BFrSmall
import BCrUp
import BCrCross
import BSpLayer
import BExBack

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

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The first signed sum stays small after the same finite exclusion,
    since it is bounded by the first sum of the retained magnitudes. -/
theorem bkr_small (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BCrSmall Q e o (BODiv Q e o (BSpRough Q e o t G)) := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have row := bsp_rough_data w data ht nt
  have small := bfr_small w data ht nt (bmag_small w hA hB mask nh path)
  apply bcr_up w row
  intro m hm nm
  obtain ⟨b,hb,late⟩ := small m hm nm
  refine ⟨b,hb,?_⟩
  intro n x y z hn nn bn read mx sq
  obtain ⟨a,mag,box⟩ := bsm_size w row read
  obtain ⟨v,ma,_⟩ := am_total w (cd_axis w hm) a
  exact be_extent w (bk_upper w (late n a v z hn nn bn mag ma sq))
    (bq_box_mul w (be_self w hm) box mx ma)

/-- A fade at any later depth supplies arbitrarily late small values
    of the actual restricted total. The exclusion is before the last
    pass. No fade of the intervening layers is used. -/
theorem bkr_often (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (ij : IntrinsicSum Q i e j) (jl : Within Q e o j l)
    (fade : BOFades Q e o (BUCoeff Q e o A B h) l) :
    ∀ b, rc_count Q e o b → ∃ n, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧
      ∀ a u, BOTotal Q e o (BODiv Q e o (BSpRough Q e o t G)) n a → am_mul Q e o n n u → Box Q e o a u := by
  have base := (bu_reading w hA hB mask).1
  have data := (bo_layer w base path).2
  have row := bsp_rough_data w data ht nt
  obtain ⟨d,hd,jd⟩ := jl
  obtain ⟨r,ed⟩ := (an_group w).reversible.toProbeSum.total e d
  have ir := az_rotate w ij ed jd
  have hr := count_add w (count_one w) hd ed
  have pass := bsp_layer w hA hB mask path ((bsp_split w base path hr ir).mp fade) ht nt
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have recur := bex_descend w (bo_repeat_data w row)
    ((bsp_split w row (bo_more (bo_begin am_refl) oe) hd ed).mp pass)
  have small := bkr_small w hA hB mask nh path ht nt
  intro b hb
  obtain ⟨n,a,y,u,hn,⟨c,hc,nc,bc⟩,read,ea,nu,box⟩ :=
    bcr_cross w (bo_repeat_data w row) small recur e b (count_one w) (am_one_live w) hb
  have nn := (ro_rise w (roc_nonnegative w hb) ⟨roc_nonnegative w hc,nc⟩ bc).2
  refine ⟨n,hn,nn,⟨c,hc,bc⟩,?_⟩
  intro x v full nv
  have ax := (bo_sum_data w (bo_sum_data w (bo_repeat_data w row))).2.2 n n a x hn nn am_refl read full
  have yx := am_trans (am_congr w ea am_one_left am_refl am_refl) ax
  have uv := am_congr w nu nv am_refl am_refl
  exact be_extent w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr uv⟩ (bo_box w yx box)

#print axioms bkr_small
#print axioms bkr_often
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

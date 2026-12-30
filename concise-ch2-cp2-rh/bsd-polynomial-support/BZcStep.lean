import BZcDelay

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

theorem bzc_above (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pL : Within Q e o p l) : Smaller Q e o e l := by
  obtain ⟨t,ht,et⟩ := within_trans w (be_pos w hp.1 hp.2.1) pL
  exact ⟨t,ht,fun to' => hp.2.2.1 (count_bound_antisymm w
    (within_trans w pL ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_rev ((rc_add_zero w to').mp et))⟩) (be_pos w hp.1 hp.2.1)),et⟩

/-- Restore the retained prime on the first scan itself. -/
theorem bzc_filter (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (hp : CountPrime Q e o p)
    (rel : BEFilter Q e o p a F G)
    (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j)
    (ee : IntrinsicSum Q e e v) (ve : IntrinsicSum Q v e u)
    (uj : rpow_at Q e o u j r) (good : BZcPrime Q e o j s u p a)
    (hc : rc_count Q e o c) (rc : am_mul Q e o r c d)
    (band : BZcBand Q e o j s c G) : BZcBand Q e o j s d F := by
  have hu := rc_succ (rc_succ (count_one w) ee) ve
  have hd := count_mul w (bmo_count w hu uj) hc rc
  have step := bk_stride w data hp.1 hp.2.1
  intro n x hn nn obs
  refine row_count_descent w (fun i => ∀ y, ¬ SameRow Q i o → BOScan Q e o F o i y →
    BZcSize Q e o j s d i y) ?_ hn x nn obs
  intro i hi earlier y ni read
  obtain ⟨b,l,hb,ab,pp,first,second,_⟩ := good
  have hl := count_mul w hp.1 hp.1 pp
  have pl := be_mono w hp.1 (be_pos w hp.1 hp.2.1)
    (am_one_right w (cd_axis w hp.1)) pp
  have ha := am_star_axis w (whole_real w (be_integer w ab))
  obtain ⟨z,q,t,stride,twice,old,L',R',S',pq,az,yl,tr⟩ :=
    be_scan w step (bk_stride w step hp.1 hp.2.1) out (cd_axis w hp.1) ha rel read
  have square : BOScan Q e o (BKStride Q e o F l) o i q :=
    bsx_scan (F:=BKStride Q e o (BKStride Q e o F p) p)
      (fun _ _ hit => be_square_pair w hp.1 hp.2.1 pp (fun _ _ v => v) hit) twice
  exact bzc_three w ee ve (bzc_room w hu uj hc rc hi (band i t hi ni old))
    (bzc_stride w data hs sj hu hd hp.1 (bzc_above w hp (bo_inside w)) hb
      first hi ni earlier stride ab az)
    (bzc_stride w data hs sj hu hd hl (bzc_above w hp pl) hp.1
      second hi ni earlier square (be_self w hp.1) pq) tr yl

/-- A divisor pass contributes one further delayed copy. -/
theorem bzc_diff (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (hp : CountPrime Q e o p)
    (rel : BSpDiff Q e o p F G)
    (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j)
    (ee : IntrinsicSum Q e e v) (ve : IntrinsicSum Q v e u)
    (uj : rpow_at Q e o u j r) (save : BZcSafe Q e o j s u p e)
    (hc : rc_count Q e o c) (rc : am_mul Q e o r c d)
    (band : BZcBand Q e o j s c G) : BZcBand Q e o j s d F := by
  have hu := rc_succ (rc_succ (count_one w) ee) ve
  have hd := count_mul w (bmo_count w hu uj) hc rc
  have step := bk_stride w data hp.1 hp.2.1
  intro n x hn nn obs
  refine row_count_descent w (fun i => ∀ y, ¬ SameRow Q i o → BOScan Q e o F o i y →
    BZcSize Q e o j s d i y) ?_ hn x nn obs
  intro i hi earlier y ni read
  obtain ⟨z,stride⟩ := (bo_sum_data w step).1 i hi ni
  obtain ⟨t,old⟩ := (bo_sum_data w out).1 i hi ni
  have ty := bsp_diff_scan w step out rel read stride old
  have small := bzc_room w hu uj hc rc hi (band i t hi ni old)
  have blank : BZcRoom Q e o j s u d i o := by
    obtain ⟨b,l,hb,_,ub,size⟩ := small
    exact ⟨b,l,hb,be_extent w (byn_zero w hb) (be_self w (rc_null am_refl)),ub,size⟩
  exact bzc_three w ee ve small (bzc_stride w data hs sj hu hd hp.1
    (bzc_above w hp (bo_inside w)) (count_one w) save hi ni earlier stride
    (be_self w (count_one w)) am_one_left) blank ty ((rc_add_zero w am_refl).mpr am_refl)

#print axioms bzc_above
#print axioms bzc_filter
#print axioms bzc_diff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

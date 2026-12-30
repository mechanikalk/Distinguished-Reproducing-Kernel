import BYcRead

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

/-- Entries beyond m have reciprocal weight at most 1/m. -/
theorem byc_tail (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hl : rc_count Q e o l) (hm : rc_count Q e o m) (hn : rc_count Q e o n)
    (mn : Within Q e o m n)
    (old : BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o m a)
    (new : BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o n b)
    (read : BOScan Q e o (BSmSize Q e o G) o n u)
    (ma : am_mul Q e o m a x) (mb : am_mul Q e o m b y)
    (lu : am_mul Q e o l u v) (xv : IntrinsicSum Q x v z) : Within Q e o y z := by
  have src := bmag_size_data w data
  refine row_count_descent w (fun i => ∀ b u y v z, Within Q e o m i →
    BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o i b →
    BOScan Q e o (BSmSize Q e o G) o i u →
    am_mul Q e o m b y → am_mul Q e o l u v → IntrinsicSum Q x v z →
    Within Q e o y z) ?_ hn b u y v z mn new read mb lu xv
  intro j hj ih b u y v z mj cut scan mb lu xv
  rcases hs_row_cases w m j with eq|ne
  · have xy := am_congr w ma mb am_refl (bcn_mean_equal w src eq old cut)
    exact ⟨v,count_mul w hl (biv_seen w scan (fun _ _ _ _ _ hit => hit.1)).1 lu,
      (ag_rows w xy am_refl am_refl).mp xv⟩
  have nj : ¬ SameRow Q j o := by
    intro jo
    obtain ⟨d,hd,md⟩ := mj
    exact ne (am_trans (ro_proper w (roc_nonnegative w hm) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl jo).mp md)).1 (am_rev jo))
  obtain ⟨i,b',hi,pre,ij,rest⟩ := (bo_cases cut).resolve_left (fun t => nj t.1)
  obtain ⟨_,r,⟨q,h,hq,jq,entry,qh⟩,br⟩ := rest.resolve_right (fun t => t.1 (cd_zero w hj am_refl))
  obtain ⟨u',before⟩ := bo_exists w src (rc_null am_refl) hi
  have after := bk_next w src hi ij before entry scan
  obtain ⟨y',_,mb'⟩ := cd_mul w hm (byc_pos w pre)
  obtain ⟨v',_,lu'⟩ := cd_mul w hl (biv_seen w before (fun _ _ _ _ _ hit => hit.1)).1
  obtain ⟨z',xv'⟩ := (an_group w).reversible.toProbeSum.total x v'
  have prev := ih i hi ⟨e,count_one w,am_one_live w,ij⟩ b' u' y' v' z'
    (bqh_back w ij mj ne) pre before mb' lu' xv'
  have hr := count_mul w hq entry.1 qh
  obtain ⟨k,_,mr⟩ := cd_mul w hm hr
  obtain ⟨t,_,lh⟩ := cd_mul w hl entry.1
  have jr := bhc_assoc w jq qh lh
  have kt := be_mono w hr mj (aq_comm w mr (cd_axis w hr)) (aq_comm w jr (cd_axis w hr))
  exact bds_harmonic_add w prev kt (ag_distrib w br mb' mr mb)
    (defect_assoc w xv' (ag_distrib w after lu' lh lu) xv)

#print axioms byc_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

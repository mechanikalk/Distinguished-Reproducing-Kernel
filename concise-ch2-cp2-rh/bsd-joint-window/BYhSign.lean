import BYhStep
import BBMiddle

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

/-- Fix the sign before choosing any later index. The threshold
    giving the lower bound can vary with the index. -/
theorem byh_sign (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hb : rc_count Q e o b) :
    ∃ j z, rc_count Q e o j ∧ ¬ SameRow Q j o ∧ Within Q e o b j ∧
      (SameRow Q z m ∨ IntrinsicSum Q z m o) ∧
      ∀ n x a s y, rc_count Q e o n → Within Q e o j n → BOTotal Q e o G n x →
        BOTotal Q e o (BSmSize Q e o G) n a → am_mul Q e o n n s → am_mul Q e o z x y →
        BYhHit Q e o G m b ∨ (Within Q e o a y ∨ Within Q e o s y) := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have sums := bo_sum_data w data
  have costs := bo_sum_data w (bmag_size_data w data)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l₀,hl₀,late⟩ := byb_sign_jump w hA hB mask nh path hm
  obtain ⟨k,hk,other⟩ := bcv_first w hA hB mask nh path m hm nm
  obtain ⟨l,hl,both⟩ := bb_middle_after w hl₀ hk
  obtain ⟨q,bl⟩ := plus b l
  obtain ⟨j,qj⟩ := plus q e
  have hq := count_add w hb hl bl
  have hj := rc_succ hq qj
  have nj := roc_live w hq qj
  have bj := within_trans w ⟨l,hl,bl⟩ ⟨e,count_one w,qj⟩
  have lj := within_trans w ⟨b,hb,an_swap w bl⟩ ⟨e,count_one w,qj⟩
  obtain ⟨s,first⟩ := bo_exists w sums (rc_null am_refl) hj
  obtain ⟨z,p,sign,zs,hp⟩ := byb_sign_start w hm (bo_signed w sums first)
  have box : Box Q e o z m := by
    rcases sign with zm|zm
    · exact ⟨m,hm,bo_inside w,.inl zm⟩
    exact ⟨m,hm,bo_inside w,.inr (an_swap w zm)⟩
  refine ⟨j,z,hj,nj,bj,sign,?_⟩
  intro n x a s y hn
  refine rc_induct hn (fun r => ∀ u v s t, Within Q e o j r →
    BOTotal Q e o G r u → BOTotal Q e o (BSmSize Q e o G) r v → am_mul Q e o r r s →
    am_mul Q e o z u t → BYhHit Q e o G m b ∨ (Within Q e o v t ∨ Within Q e o s t)) ?_ ?_ x a s y
  · rintro r ro _ _ _ _ ⟨d,hd,jd⟩
    exact (nj (ro_proper w (roc_nonnegative w hj) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl ro).mp jd)).1).elim
  intro r n hr prev rn x a s' y jn total cost sq zx
  have hn := rc_succ hr rn
  have nn := roc_live w hr rn
  rcases hs_row_cases w j n with eq|ne
  · have sx := (bo_sum_data w sums).2.2 j n _ x hj nj eq first total
    have hy := count_move w hp (am_congr w zs zx am_refl sx)
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    exact byh_step w data hm sign hn nn (within_trans w bj jn) total cost sq zx hy (zero y).2
      ⟨o,rc_null am_refl,⟨a,byb_sign_count w cost,(zero a).1⟩,.inl am_refl⟩
      ⟨o,rc_null am_refl,⟨s',count_mul w hn hn sq,(zero s').1⟩,.inl am_refl⟩
  obtain ⟨u,old⟩ := bo_exists w sums (rc_null am_refl) hr
  obtain ⟨v,abs⟩ := bo_exists w costs (rc_null am_refl) hr
  obtain ⟨f',_,rr⟩ := cd_mul w hr hr
  obtain ⟨g,zu,_⟩ := am_total w (bx_box_axis w box) u
  rcases prev u v f' g (bqh_back w rn jn ne) old abs rr zu with done|lower
  · exact .inl done
  have hg : rc_count Q e o g := by
    rcases lower with ⟨d,hd,vd⟩|⟨d,hd,fd⟩
    · exact count_add w (byb_sign_count w abs) hd vd
    exact count_add w (count_mul w hr hr rr) hd fd
  obtain ⟨c,scan⟩ := bo_exists w data (rc_null am_refl) hn
  obtain ⟨d,zc,_⟩ := am_total w (bx_box_axis w box) c
  obtain ⟨ln,kn,_⟩ := both n (within_trans w lj jn)
  have gd := ag_distrib w (bk_next w sums hr rn old scan total) zu zc zx
  refine byh_step w data hm sign hn nn (within_trans w bj jn) total cost sq zx hg gd
    (late n c a z d hn ln scan cost box zc) ?_
  obtain ⟨v',mc,_⟩ := am_total w (cd_axis w hm) c
  have small := other n c v' s' hn nn kn scan mc sq
  rcases sign with zm|zm
  · exact bo_box w (am_congr w mc zc (am_rev zm) am_refl) small
  exact be_neg w (ad_right w (an_group w) (an_swap w zm) mc zc am_zero_left) small

#print axioms byh_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

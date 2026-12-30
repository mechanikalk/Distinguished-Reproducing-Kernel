import BYbSignStep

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

/-- One sign is fixed at a common starting index. At each subsequent
    endpoint it gives the strict comparison, or the same row has an
    observed small signed total at or beyond the prescribed cutoff. -/
theorem byb_sign (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hm : rc_count Q e o m) (hb : rc_count Q e o b) :
    ∃ j z, rc_count Q e o j ∧ ¬ SameRow Q j o ∧ Within Q e o b j ∧
      (SameRow Q z m ∨ IntrinsicSum Q z m o) ∧
      ∀ n x a y, rc_count Q e o n → Within Q e o j n → BOTotal Q e o G n x →
        BOTotal Q e o (BSmSize Q e o G) n a → am_mul Q e o z x y →
        Smaller Q e o a y ∨ BYbSmall Q e o G m b := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have sums := bo_sum_data w data
  have costs := bo_sum_data w (bmag_size_data w data)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,hl,late⟩ := byb_sign_jump w hA hB mask nh path hm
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
  intro n x a y hn
  refine rc_induct hn (fun r => ∀ u v t, Within Q e o j r →
    BOTotal Q e o G r u → BOTotal Q e o (BSmSize Q e o G) r v →
    am_mul Q e o z u t → Smaller Q e o v t ∨ BYbSmall Q e o G m b) ?_ ?_ x a y
  · rintro r ro _ _ _ ⟨d,hd,jd⟩
    exact (nj (ro_proper w (roc_nonnegative w hj) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl ro).mp jd)).1).elim
  intro r n hr prev rn x a y jn total cost zx
  have hn := rc_succ hr rn
  have nn := roc_live w hr rn
  have now {u d : X} (hu : rc_count Q e o u) (ud : IntrinsicSum Q u d y)
      (small : Box Q e o d a) : Smaller Q e o a y ∨ BYbSmall Q e o G m b :=
    byb_sign_step w data hm sign hn nn (within_trans w bj jn) total cost zx hu ud small
  rcases hs_row_cases w j n with eq|ne
  · have sx := (bo_sum_data w sums).2.2 j n s x hj nj eq first total
    have hy := count_move w hp (am_congr w zs zx am_refl sx)
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    exact now hy (zero y).2 ⟨o,rc_null am_refl,⟨a,byb_sign_count w cost,(zero a).1⟩,.inl am_refl⟩
  obtain ⟨u,old⟩ := bo_exists w sums (rc_null am_refl) hr
  obtain ⟨v,abs⟩ := bo_exists w costs (rc_null am_refl) hr
  obtain ⟨t,zu,_⟩ := am_total w (bx_box_axis w box) u
  rcases prev u v t (bqh_back w rn jn ne) old abs zu with ⟨g,hg,_,vg⟩|small
  · obtain ⟨c,scan⟩ := bo_exists w data (rc_null am_refl) hn
    obtain ⟨d,zc,_⟩ := am_total w (bx_box_axis w box) c
    have td := ag_distrib w (bk_next w sums hr rn old scan total) zu zc zx
    exact now (count_add w (byb_sign_count w abs) hg vg) td
      (late n c a z d hn (within_trans w lj jn) scan cost box zc)
  exact .inr small

#print axioms byb_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

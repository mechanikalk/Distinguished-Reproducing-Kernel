import BOrReturn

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

/-- Use the actual quotient of the endpoint to bound every first
    sum read on this spacing. The same cutoff works for every spacing. -/
theorem bam_cap (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (small : BCrSmall Q e o G)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ b, rc_count Q e o b ∧ ∀ p z n a c x y b₁,
      rc_count Q e o p → ¬ SameRow Q p o → Within Q e o b z →
      rc_count Q e o n → CountDivision Q e o p n z b₁ →
      BKAt Q e o G n p a → BKAt Q e o (BAOnes Q e) n p c →
      am_mul Q e o k a x → am_mul Q e o z c y → Box Q e o x y := by
  obtain ⟨b,hb,bound⟩ := bor_first_bound w data small hk nk
  refine ⟨b,hb,?_⟩
  intro p z n a c x y b₁ hp np bz _ endDiv left right ka pc
  have ones := ba_ones w
  have out := bo_sum_data w (bk_stride w ones hp np)
  refine left (fun i u => Within Q e o i n → ∀ v r s,
    BKAt Q e o (BAOnes Q e) i p v → am_mul Q e o k u r → am_mul Q e o z v s →
      Box Q e o r s) ?_ ?_ (bo_inside w) c x y right ka pc
  · intro i u io uo _ v r s scan ku pv
    have ro := (am_zero w ku).mpr (.inr uo)
    have so := (am_zero w pv).mpr (.inr (bk_empty w io scan))
    exact ⟨s,rc_null so,bo_inside w,.inl (am_trans ro (am_rev so))⟩
  intro i d u v hi ih id step dz t r s scan kv pt
  have hd := rc_succ hi id
  obtain ⟨_,g,dg,ug⟩ := step.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
  obtain ⟨h,dh⟩ := out.1 d hd (roc_live w hi id)
  obtain ⟨l,prev⟩ := bo_exists w out (rc_null am_refl) hi
  obtain ⟨j,_,div,first⟩ := bor_stride_read w data hp np hd dg
  obtain ⟨_,_,alt,second⟩ := bor_stride_read w ones hp np hd dh
  have hj := am_trans (ba_triangle_scan w second) (am_rev (residue_unique w hp div alt).1)
  obtain ⟨count,hr,_,m,pj,mr⟩ := div
  have jp := bwn_budget_floor w hp count endDiv pj (within_trans w ⟨_,hr,mr⟩ dz)
  obtain ⟨U,ku,_⟩ := am_total w (cd_axis w hk) u
  obtain ⟨V,pl,_⟩ := am_total w (cd_axis w endDiv.1) l
  obtain ⟨R,kg,_⟩ := am_total w (cd_axis w hk) g
  obtain ⟨S,ph,_⟩ := am_total w (cd_axis w endDiv.1) h
  exact be_plus w (ih (within_trans w ⟨e,count_one w,id⟩ dz) l U V prev ku pl)
    (bound z j g R S endDiv.1 bz count jp first kg (am_move w ph am_refl hj am_refl))
    (ag_distrib w ug ku kg kv) (ag_distrib w (bk_next w out hi id prev dh scan) pl ph pt)

#print axioms bam_cap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

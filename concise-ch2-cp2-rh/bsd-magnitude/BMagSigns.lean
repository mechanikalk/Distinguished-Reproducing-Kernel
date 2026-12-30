import BMagFlat
import BMagShift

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

/-- Clear each entry at its own index. The quotient is one at
    every positive index, so this keeps the original positive part. -/
theorem bmag_part_data (w : rw_marked Q e o f M D P) (data : BOData Q e o F) :
    BOData Q e o (fun i y => BNpPart Q e o F i i y) := by
  refine ⟨fun i hi ni => (bnp_part w data hi).1 i hi ni,
    fun _ _ _ _ hit => .inl (bnp_count w hit),?_⟩
  intro i j u v hi ni ij iu jv
  have hj := count_move w hi ij
  obtain ⟨q,x,hq,jq,jx,cut⟩ := jv.resolve_left
    (fun miss => miss.1 ⟨e,count_one w,am_one_right w (cd_axis w hj)⟩)
  exact (bnp_part w data hi).2.2 i j u v hi ni ij iu
    (.inr ⟨q,x,hq,am_move w jq am_refl am_refl (am_rev ij),jx,cut⟩)

/-- At unit weight a count remains unchanged. Its opposite
    contributes zero, including when both readings are zero. -/
theorem bmag_part (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) (ix : F i x)
    (iy : BNpPart Q e o F i i y) :
    (rc_count Q e o x → SameRow Q x y) ∧
    (∀ t, rc_count Q e o t → IntrinsicSum Q t x o → SameRow Q y o) := by
  have one := am_one_right w (cd_axis w hi)
  have single := (bnp_part w data hi).2.2
  have keep : rc_count Q e o x → SameRow Q x y := fun hx =>
    single i i x y hi ni am_refl (.inr ⟨e,x,count_one w,one,ix,.inl ⟨hx,am_one_left⟩⟩) iy
  refine ⟨keep,?_⟩
  intro t ht tx
  rcases hs_row_cases w t o with to'|nt
  · have xo := (rc_add_zero w to').mp (an_swap w tx)
    exact am_trans (am_rev (keep (rc_null xo))) xo
  exact single i i y o hi ni am_refl iy
    (.inr ⟨e,x,count_one w,one,ix,.inr ⟨⟨t,ht,nt,an_swap w tx⟩,am_refl⟩⟩)

/-- The same two entries give both identities. The negative
    contribution added to the signed value gives the positive
    contribution, and the two contributions sum to the magnitude. -/
theorem bmag_parts (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) (ix : F i x)
    (iy : BNpPart Q e o F i i y) (iz : BNpPart Q e o (BNpFlip Q o F) i i z) :
    IntrinsicSum Q x z y ∧ ∀ a, BSmSize Q e o F i a → IntrinsicSum Q y z a := by
  have first := bmag_part w data hi ni ix iy
  have flip := bnp_flip w data
  have mag := (bmag_size_data w data).2.2
  rcases data.2.1 i x hi ni ix with hx|⟨t,ht,tx⟩
  · obtain ⟨t,xt⟩ := (an_group w).reversible.onto x o
    have zo := (bmag_part w flip hi ni ⟨x,ix,xt⟩ iz).2 x hx xt
    have xy := first.1 hx
    refine ⟨(rc_add_zero w zo).mpr xy,?_⟩
    intro a ia
    have xa := mag i i x a hi ni am_refl ⟨hx,x,ix,.inl am_refl⟩ ia
    exact (rc_add_zero w zo).mpr (am_trans (am_rev xy) xa)
  have yo := first.2 t ht tx
  have tz := (bmag_part w flip hi ni ⟨x,ix,an_swap w tx⟩ iz).1 ht
  refine ⟨(ag_rows w am_refl tz (am_rev yo)).mp (an_swap w tx),?_⟩
  intro a ia
  have ta := mag i i t a hi ni am_refl ⟨ht,x,ix,.inr tx⟩ ia
  exact an_swap w ((rc_add_zero w yo).mpr (am_trans (am_rev tz) ta))

/-- When the signed double scan fades but the magnitudes fail
    the linear test, each sign on its own fails that test. -/
theorem bmag_signs (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (large : ¬ BSzFlat Q e o (BSmSize Q e o F)) (thin : BOThin Q e o F) :
    (¬ BSzFlat Q e o (fun n x => BNpPart Q e o F n n x)) ∧
    (¬ BSzFlat Q e o (fun n x => BNpPart Q e o (BNpFlip Q o F) n n x)) := by
  let U := fun n x => BNpPart Q e o F n n x
  let V := fun n x => BNpPart Q e o (BNpFlip Q o F) n n x
  have up : BOData Q e o U := bmag_part_data w data
  have down : BOData Q e o V := bmag_part_data w (bnp_flip w data)
  have eq := bin_thin w data down up
    (fun _ _ _ _ hi ni ix iz iy => (bmag_parts w data hi ni ix iy iz).1) thin
  have both : BSzFlat Q e o U → BSzFlat Q e o V → False := by
    intro left right
    apply large
    refine bsz_flat_add w up down left right ?_
    intro i y z a hi ni iy iz ia
    obtain ⟨x,ix⟩ := data.1 i hi ni
    exact (bmag_parts w data hi ni ix iy iz).2 a ia
  constructor
  · intro left
    exact both left (bmag_flat w down (fun _ _ _ _ => bnp_count w)
      (eq.mpr (bsz_flat_thin w up (fun _ _ _ _ => bnp_count w) left)))
  intro right
  exact both (bmag_flat w up (fun _ _ _ _ => bnp_count w)
    (eq.mp (bsz_flat_thin w down (fun _ _ _ _ => bnp_count w) right))) right

#print axioms bmag_part_data
#print axioms bmag_part
#print axioms bmag_parts
#print axioms bmag_signs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

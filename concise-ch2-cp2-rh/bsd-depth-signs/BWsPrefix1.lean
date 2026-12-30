import BMdReturn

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


/-- At each cleared index, the signed entry plus its magnitude is
    twice the positive part. The same quotient is used for all three. -/
theorem bws_prefix_term (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hl : rc_count Q e o l)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (slice : BSpSlice Q e o F l i s)
    (part : BNpPart Q e o F l i u)
    (mag : BNpPart Q e o (BSmSize Q e o F) l i a)
    (uu : IntrinsicSum Q u u b) : IntrinsicSum Q s a b := by
  obtain ⟨q,x,hq,iq,ix,qx⟩ := slice
  have pos := (bnp_part w data hl).2.2
  have abs' := (bnp_part w (bmag_size_data w data) hl).2.2
  have ho : rc_count Q e o o := rc_null am_refl
  rcases bsp_compare w ho (data.2.1 i x hi ni ix) with ⟨z,hz,oz⟩|neg
  · have hx := count_add w ho hz oz
    have us := pos i i u s hi ni am_refl part
      (.inr ⟨q,x,hq,iq,ix,.inl ⟨hx,qx⟩⟩)
    have as' := abs' i i a s hi ni am_refl mag
      (.inr ⟨q,x,hq,iq,⟨hx,x,ix,.inl am_refl⟩,.inl ⟨hx,qx⟩⟩)
    exact (ag_rows w us (am_trans us (am_rev as')) am_refl).mp uu
  have uo := pos i i u o hi ni am_refl part
    (.inr ⟨q,x,hq,iq,ix,.inr ⟨neg,am_refl⟩⟩)
  obtain ⟨z,hz,_,xz⟩ := neg
  obtain ⟨d,_,qz⟩ := cd_mul w hq hz
  have da := abs' i i d a hi ni am_refl
    (.inr ⟨q,z,hq,iq,⟨hz,x,ix,.inr (an_swap w xz)⟩,.inl ⟨hz,qz⟩⟩) mag
  have ob := am_trans (am_rev uo) ((rc_add_zero w uo).mp uu)
  exact (ag_rows w am_refl da ob).mp (ag_distrib w xz qx qz (am_zero_right w (cd_axis w hq)))

/-- Sum the equality across the actual signed scan. -/
theorem bws_prefix_sum (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hl : rc_count Q e o l)
    (scan : BOScan Q e o (BSpSlice Q e o F l) o n s)
    (part : BOScan Q e o (BNpPart Q e o F l) o n u)
    (mag : BOScan Q e o (BNpPart Q e o (BSmSize Q e o F) l) o n a) :
    ∃ b, IntrinsicSum Q u u b ∧ IntrinsicSum Q s a b := by
  have pos := bnp_part w data hl
  have abs' := bnp_part w (bmag_size_data w data) hl
  have plus := (an_group w).reversible.toProbeSum.total
  refine scan (fun i y => ∀ u a, BOScan Q e o (BNpPart Q e o F l) o i u →
    BOScan Q e o (BNpPart Q e o (BSmSize Q e o F) l) o i a →
    ∃ b, IntrinsicSum Q u u b ∧ IntrinsicSum Q y a b) ?_ ?_ u a part mag
  · intro i y io yo u a left right
    have uo := bk_empty w io left
    exact ⟨o,(rc_add_zero w uo).mpr uo,(rc_add_zero w (bk_empty w io right)).mpr yo⟩
  intro i j y z hi ih ij step u a left right
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  obtain ⟨_,x,jx,yx⟩ := step.resolve_right (fun no => no.1 (cd_zero w hj am_refl))
  obtain ⟨v,jv⟩ := pos.1 j hj nj
  obtain ⟨r,jr⟩ := abs'.1 j hj nj
  obtain ⟨k,old⟩ := bo_exists w pos (rc_null am_refl) hi
  obtain ⟨m,prev⟩ := bo_exists w abs' (rc_null am_refl) hi
  obtain ⟨b,kk,ym⟩ := ih k m old prev
  obtain ⟨d,vv⟩ := plus v v
  obtain ⟨c,bd⟩ := plus b d
  have kv := bk_next w pos hi ij old jv left
  have mr := bk_next w abs' hi ij prev jr right
  have xr := bws_prefix_term w data hl hj nj jx jv jr vv
  exact ⟨c,bp_grid w kk vv bd kv kv,bp_grid w ym xr bd yx mr⟩

#print axioms bws_prefix_term
#print axioms bws_prefix_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

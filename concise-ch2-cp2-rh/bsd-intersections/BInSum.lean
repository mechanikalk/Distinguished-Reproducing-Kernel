import BInLinear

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- An entrywise identity a F + i G = H survives an entire signed
    prefix without any constraints on the signs of its summands. -/
theorem bin_linear_sum (w : rw_marked Q e o f M D P)
    (out : BOData Q e o G) (aux : BOData Q e o H) (ra : Aligned Q e a)
    (hi : rc_count Q e o i) (rel : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → G n y → H n z → BInLinear Q e o a i x y z)
    (left : BOScan Q e o F o m x) (right : BOScan Q e o G o m y)
    (last : BOScan Q e o H o m z) : BInLinear Q e o a i x y z := by
  have plus := (an_group w).reversible.toProbeSum.total
  have ri := cd_axis w hi
  have pair : ∃ r s, BOScan Q e o G o m r ∧ BOScan Q e o H o m s ∧
      BInLinear Q e o a i x r s := by
    refine left (fun j u => ∃ r s, BOScan Q e o G o j r ∧ BOScan Q e o H o j s ∧
      BInLinear Q e o a i u r s) ?_ ?_
    · intro j u jo uo
      exact ⟨o,o,bo_start jo am_refl,bo_start jo am_refl,o,o,
        am_move w (am_zero_right w ra) am_refl (am_rev uo) am_refl,
        am_zero_right w ri,(rc_add_zero w am_refl).mpr am_refl⟩
    rintro j b u v hj ⟨r,s,prev,old,h,k,au,ir,hk⟩ jb step
    have hb := rc_succ hj jb
    have nb := roc_live w hj jb
    obtain ⟨hit,l,bl,ul⟩ := step.resolve_right (fun no => no.1 (cd_zero w hb am_refl))
    obtain ⟨q,bq⟩ := out.1 b hb nb
    obtain ⟨t,bt⟩ := aux.1 b hb nb
    obtain ⟨c,f',al,iq,cf⟩ := rel b l q t hb nb bl bq bt
    obtain ⟨R,rq⟩ := plus r q
    obtain ⟨S,st⟩ := plus s t
    obtain ⟨U,av,_⟩ := am_total w ra v
    obtain ⟨V,iR,_⟩ := am_total w ri R
    exact ⟨R,S,bo_next hj prev jb (.inl ⟨hit,q,bq,rq⟩),
      bo_next hj old jb (.inl ⟨hit,t,bt,st⟩),
      U,V,av,iR,bp_grid w hk cf st (ag_distrib w ul au al av) (ag_distrib w rq ir iq iR)⟩
  obtain ⟨r,s,prev,old,h,k,ax,ir,hk⟩ := pair
  exact ⟨h,k,ax,am_move w ir am_refl (bk_same w out prev right) am_refl,
    (ag_rows w am_refl am_refl (bk_same w aux old last)).mp hk⟩

theorem bin_linear_total (w : rw_marked Q e o f M D P)
    (out : BOData Q e o G) (aux : BOData Q e o H) (ra : Aligned Q e a)
    (hi : rc_count Q e o i) (rel : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → G n y → H n z → BInLinear Q e o a i x y z)
    (left : BOTotal Q e o F m x) (right : BOTotal Q e o G m y)
    (last : BOTotal Q e o H m z) : BInLinear Q e o a i x y z :=
  bin_linear_sum (F:=BOScan Q e o F o) w (bo_sum_data w out) (bo_sum_data w aux) ra hi
    (fun _ _ _ _ _ _ => bin_linear_sum w out aux ra hi rel) left right last

#print axioms bin_linear_sum
#print axioms bin_linear_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

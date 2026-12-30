import BDsSide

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

theorem bds_box (w : rw_marked Q e o f M D P) (hx : Whole Q e o x)
    (xy : IntrinsicSum Q x y o) (xs : Within Q e o x s)
    (ys : Within Q e o y s) : Box Q e o x s := by
  rcases hx with hx|⟨a,ha,ax⟩
  · exact ⟨x,hx,xs,.inl am_refl⟩
  have ya := (an_group w).cancel xy (an_swap w ax) am_refl
  exact ⟨y,count_move w ha (am_rev ya),ys,.inr (an_swap w xy)⟩

/-- If one sign grows at most linearly, the next test forces
    the original test, including the other sign at every late input. -/
theorem bds_down (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (swing : BDsSwing Q e o F) (side : BDsSide Q e o F) : BOThin Q e o F := by
  intro m hm nm
  have grp := an_group w
  obtain ⟨k,c,km,hk,hc,bound⟩ := bds_side w data side hm
  obtain ⟨j,kj⟩ := grp.reversible.onto k o
  have jm : SameRow Q j m ∨ IntrinsicSum Q j m o := by
    rcases km with eq|neg
    · exact .inr (an_swap w ((ag_rows w eq am_refl am_refl).mp kj))
    exact .inl (grp.cancel kj neg am_refl)
  have hj : Whole Q e o j := by
    rcases jm with eq|neg
    · exact .inl (count_move w hm (am_rev eq))
    exact .inr ⟨m,hm,an_swap w neg⟩
  obtain ⟨b,hb,force⟩ := swing m c e hm nm hc (count_one w)
  obtain ⟨l,hl,after⟩ := bb_middle_after w hb hc
  refine ⟨l,hl,?_⟩
  intro n u y s hn nz ln read mu nn
  obtain ⟨bn,cn,_⟩ := after n ln
  obtain ⟨x,ku,_⟩ := am_total w (am_star_axis w (whole_real w hk)) u
  obtain ⟨z,ju,_⟩ := am_total w (am_star_axis w (whole_real w hj)) u
  obtain ⟨t,_,ct⟩ := cd_mul w hc hn
  have xs := within_trans w (bound n u x t hn nz read ku ct)
    (be_mono w hn cn (aq_comm w ct (cd_axis w hn)) nn)
  have hu := bo_signed w (bo_sum_data w data) read
  rcases bds_bound w (whole_mul w hj hu ju) (count_mul w hn hn nn) with large|zs
  · obtain ⟨i,_,v,a,d,hi,ni,_,_,old,kv,ci,high⟩ :=
      force n u s j k z hn nz bn read nn jm (an_swap w kj) ju large
    exact (read_no_back w high (bound i v a d hi ni old kv ci)).elim
  have xz := ad_right w grp kj ku ju am_zero_left
  have box := bds_box w (whole_mul w hk hu ku) xz xs zs
  rcases km with eq|neg
  · exact bo_box w (am_congr w ku mu eq am_refl) box
  exact be_neg w (ad_right w grp neg ku mu am_zero_left) box

#print axioms bds_box
#print axioms bds_down
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import BPCut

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


variable {g h A B R S U V W Y Z : X}

/-- The two first changes in the original affine equation agree.
    The definition mentions neither a third point nor the trace. -/
def BPContact (Q : X → X → Prop) (e o m W Y : X) : Prop :=
  ∃ x y z t, am_mul Q e o W W x ∧ IntrinsicSum Q x x y ∧ IntrinsicSum Q y x z ∧
    am_mul Q e o m Y t ∧ IntrinsicSum Q t t z

theorem bp_grid (w : rw_marked Q e o f M D P) (ab : IntrinsicSum Q a b x)
    (cd : IntrinsicSum Q c d y) (xy : IntrinsicSum Q x y z)
    (ac : IntrinsicSum Q a c u) (bd : IntrinsicSum Q b d v) : IntrinsicSum Q u v z := by
  obtain ⟨_,xc⟩ := (an_group w).reversible.toProbeSum.total x c
  exact az_rotate w (bp_swap w ab xc ac) bd (defect_assoc w xc cd xy)

/-- The first change measured on W³ is the sum of the changes of
    the two factors of the trace product, also at their zeros. -/
theorem bp_change (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (ea : IntrinsicSum Q e a W) (qa : IntrinsicSum Q q a r)
    (aa : am_mul Q e o a a z) (qt : IntrinsicSum Q q z t)
    (ar : am_mul Q e o a r h) (hh : IntrinsicSum Q h h j)
    (ww : am_mul Q e o W W x) (xx : IntrinsicSum Q x x y)
    (yx : IntrinsicSum Q y x k) : IntrinsicSum Q t j k := by
  have grp := an_group w
  have ra := ad_axis w aa
  have rq := an_sum_axis w am_unit (an_sum_axis w am_unit am_unit two) en
  obtain ⟨_,qx,_⟩ := am_total w rq x
  have qk := am_move w qx am_refl am_refl (grp.single
    (ad_right w grp (an_swap w en) ((ri_double w two).mpr xx) am_one_left qx) yx)
  obtain ⟨g,aq,_⟩ := am_total w ra q
  obtain ⟨B,aw,_⟩ := am_total w ra W
  obtain ⟨_,qW,_⟩ := am_total w rq W
  obtain ⟨_,qaw,_⟩ := am_total w rq B
  have step := ad_right w grp ea am_one_left aw ww
  have raw := ag_distrib w step qW qaw qk
  have qa' := aq_comm w aq rq
  have first := ag_distrib w ea (am_one_right w rq) qa' qW
  obtain ⟨U,qz,_⟩ := am_total w rq z
  have last := ag_distrib w (ag_distrib w ea (am_one_right w ra) aa aw) qa' qz qaw
  obtain ⟨_,qq⟩ := grp.reversible.toProbeSum.total q U
  obtain ⟨V,gg⟩ := grp.reversible.toProbeSum.total g g
  have sum := bp_grid w first (an_swap w last) raw qq gg
  obtain ⟨Z,zz⟩ := grp.reversible.toProbeSum.total z z
  have triple := ad_right w grp en am_one_left ((ri_double w two).mpr zz) qz
  have rest := ag_distrib w qa aq aa ar
  have more := bp_grid w rest rest hh gg zz
  have piece := defect_assoc w qt triple qq
  exact az_rotate w piece (an_swap w more) sum

#print axioms BPContact
#print axioms bp_grid
#print axioms bp_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

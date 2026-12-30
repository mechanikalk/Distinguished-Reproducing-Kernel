import AbcOutputWord

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f B H W a b d j k l m n p s t u v : X}

/-- The label and the two columns contribute lower powers whose
    product is at most jst. Thus jst ≤ B^d bounds their total degree. -/
theorem abc_output_layout (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B) (hl : rc_count Q e o l)
    (one : AbcGroups Q e o l a s) (other : AbcGroups Q e o l b t)
    (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o)
    (st : am_mul Q e o s t v) (jv : am_mul Q e o j v u)
    (bd : rpow_at Q e o B d H) (uh : Within Q e o u H) (db : Smaller Q e o d B)
    (dd : IntrinsicSum Q l l m) (mm : IntrinsicSum Q m m n)
    (dn : IntrinsicSum Q d n p) (pk : IntrinsicSum Q p e k)
    (bw : rpow_at Q e o B k W) :
    ∃ i, rc_count Q e o i ∧ Smaller Q e o i W ∧
      ∃ r, AbcWord Q e o B l a j r ∧ AbcWord Q e o B l b r i := by
  obtain ⟨_,x,left⟩ := abc_layout_exists w hB eB one
  obtain ⟨_,y,right⟩ := abc_layout_exists w hB eB other
  have sx := (abc_layout_bounds w hB eB left).2.1
  have ty := (abc_layout_bounds w hB eB right).2.1
  obtain ⟨g,digits⟩ := abc_digits_exists w hB eB hj nj
  obtain ⟨_,A,_,bg,_,Aj,_⟩ := abc_digits_range w hB eB digits
  have jg : AbcFloorPower Q e o B j g := ⟨hj,A,bg,Aj⟩
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨z,xy⟩ := plus x y
  obtain ⟨h,gz⟩ := plus g z
  have vz := abc_floor_mul w hB sx ty st xy
  obtain ⟨_,C,bh,Cu⟩ := abc_floor_mul w hB jg vz jv gz
  have hd := (abc_index_order w hB eB bh bd).mpr (within_trans w Cu uh)
  exact abc_output_word w hB eB hl left right hj digits xy gz hd db dd mm dn pk bw

#print axioms abc_output_layout
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

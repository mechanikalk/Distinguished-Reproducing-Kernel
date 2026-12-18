import RHBasisCore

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

theorem basis_entry_total (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (hj : rc_count Q e o j) :
    ∃ a, BasisEntry Q e o n j a := by
  obtain ⟨l,label⟩ := zlabel_total w hn
  obtain ⟨a,read⟩ := zcoeff_total w pin (am_star_axis w (rc_self w (zlabel_count w hn label))) hj
  exact ⟨a,l,label,read⟩

theorem basis_entry_rational (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (read : BasisEntry Q e o n j a) : ZRational Q e o a := by
  obtain ⟨_,label,path⟩ := read
  exact zcoeff_rational w (zr_whole w (.inl (zlabel_count w hn label))) path

theorem basis_entry_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (x : BasisEntry Q e o n j a) (y : BasisEntry Q e o n j b) :
    a = b := by
  obtain ⟨l,label,left⟩ := x
  obtain ⟨m,other,right⟩ := y
  have eq := zlabel_unique w pin hn label other
  subst m
  exact zcoeff_single w pin left right

theorem basis_column (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (indices : ∀ j, I j → rc_count Q e o j) :
    BasisVector Q e o I (BasisEntry Q e o n) :=
  fun j hj => ⟨basis_entry_total w pin hn (indices j hj),
    fun _ => basis_entry_rational w hn,fun _ _ => basis_entry_unique w pin hn⟩

/-- Every diagonal pivot is nonzero. This uses termination at the
    recovered spectral label, without specifying any leading coefficient. -/
theorem basis_pivot (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (read : BasisEntry Q e o n n d) : ¬ SameRow Q d o := by
  obtain ⟨_,label,path⟩ := read
  exact (zcoeff_support w pin hn label path).mpr
    ⟨o,rc_null am_refl,((an_group w).reversible.toProbeSum.zero (ra_origin w) n).2⟩

/-- Earlier columns vanish in the new row. -/
theorem basis_above (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : rc_count Q e o i) (outside : ¬ Within Q e o n i)
    (read : BasisEntry Q e o i n d) : SameRow Q d o := by
  obtain ⟨_,label,path⟩ := read
  exact (zcoeff_cut w pin hi label path).mpr outside

#print axioms basis_entry_total
#print axioms basis_entry_rational
#print axioms basis_entry_unique
#print axioms basis_column
#print axioms basis_pivot
#print axioms basis_above
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

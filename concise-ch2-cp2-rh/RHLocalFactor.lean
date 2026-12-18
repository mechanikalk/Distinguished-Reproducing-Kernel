import RHCommutator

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

/-- A supplied pair a,b matches both coefficients of the companion
    determinant at norm n and shift z. The factors are unordered. -/
def SplitAt (Q : X → X → Prop) (e o n z a b : X) : Prop :=
  am_mul Q e o a b n ∧ ∃ j A, IntrinsicSum Q n z j ∧ IntrinsicSum Q j e A ∧
    IntrinsicSum Q a b A

/-- Matching the two coefficients forces z = -(a-1)(b-1), and that
    shift suffices. This works at coincident roots as well. -/
theorem split_defect (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b n)
    (ex : IntrinsicSum Q e x a) (ey : IntrinsicSum Q e y b)
    (xy : am_mul Q e o x y r) :
    SplitAt Q e o n z a b ↔ IntrinsicSum Q r z o := by
  have group := an_group w
  obtain ⟨k,xb,_⟩ := am_total w (ad_axis w xy) b
  have xr := ag_distrib w ey (am_one_right w (ad_axis w xy)) xy xb
  obtain ⟨j,bx⟩ := group.reversible.toProbeSum.total b x
  have jr := defect_assoc w bx xr (ad_right w group ex am_one_left xb ab)
  obtain ⟨A,ba⟩ := group.reversible.toProbeSum.total b a
  have je := defect_assoc w bx (an_swap w ex) ba
  constructor
  · rintro ⟨_,d,B,nz,de,ab'⟩
    have dj := group.cancel (an_swap w de) (an_swap w je) (group.single ab' (an_swap w ba))
    obtain ⟨l,rz⟩ := group.reversible.toProbeSum.total r z
    have jl := az_rotate w jr rz nz
    have lo := group.cancel jl (group.reversible.toProbeSum.zero (ra_origin w) j).2 dj
    exact (ag_rows w am_refl am_refl lo).mp rz
  exact fun rz => ⟨ab,j,A,ro_back w jr rz,je,an_swap w ba⟩

/-- The local shift exists uniquely for every scalar pair of product n.
    No expression for the two roots as powers is required. -/
theorem split_shift (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rb : Aligned Q e b) (ab : am_mul Q e o a b n) :
    ∃ z, Aligned Q e z ∧ SplitAt Q e o n z a b ∧
      ∀ t, SplitAt Q e o n t a b → t=z := by
  have group := an_group w
  obtain ⟨x,ex⟩ := group.reversible.onto e a
  obtain ⟨y,ey⟩ := group.reversible.onto e b
  obtain ⟨r,xy,_⟩ := am_total w (az_diff_axis w am_unit (ad_axis w ab) ex) y
  obtain ⟨z,rz,_⟩ := group.inverse r
  have live := az_diff_axis w (am_closed w xy (az_diff_axis w am_unit rb ey)) (am_null w) rz
  exact ⟨z,live,(split_defect w ab ex ey xy).mpr rz,fun _ other =>
    pin (rw_exact pin live) (an_unique w ((split_defect w ab ex ey xy).mp other) rz)⟩

/-- At zero shift one of the two roots is the unit. -/
theorem split_boundary (w : rw_marked Q e o f M D P)
    (ab : am_mul Q e o a b n) :
    SplitAt Q e o n o a b ↔ SameRow Q a e ∨ SameRow Q b e := by
  have group := an_group w
  obtain ⟨x,ex⟩ := group.reversible.onto e a
  obtain ⟨y,ey⟩ := group.reversible.onto e b
  obtain ⟨r,xy,_⟩ := am_total w (az_diff_axis w am_unit (ad_axis w ab) ex) y
  have one : ∀ {p t : X}, IntrinsicSum Q e p t → (SameRow Q p o ↔ SameRow Q t e) := by
    intro p t add
    exact ⟨fun h => am_rev ((rc_add_zero w h).mp add),
      fun h => group.cancel add (group.reversible.toProbeSum.zero (ra_origin w) e).2 h⟩
  exact (split_defect w ab ex ey xy).trans ((rc_add_zero w am_refl).trans
    ((am_zero w xy).trans ⟨fun h => h.elim (fun a => .inl ((one ex).mp a))
      (fun b => .inr ((one ey).mp b)),fun h => h.elim (fun a => .inl ((one ex).mpr a))
      (fun b => .inr ((one ey).mpr b))⟩))

#print axioms split_defect
#print axioms split_shift
#print axioms split_boundary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

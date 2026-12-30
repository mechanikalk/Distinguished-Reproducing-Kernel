import RHContactBlank
import RHContactCell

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


theorem contact_sym (x y : X) : Links L x y → Links L y x := fun h => h.symm

/-- Every constant-row value has the same row as the mark.
    It suffices to compare both values at a common neutral input. -/
theorem contact_name (fixed : ∀ x y z, RecoverSecond L x y z ↔ L x y z)
    (single : ∀ {x y u v}, L x y u → L x y v → SameRow (Links L) u v)
    (unit : hs_unit L e) (loop : Links L e e)
    (u : hs_unit L i) : SameRow (Links L) i e := by
  obtain ⟨z,_,cell,_⟩ := loop.elim id id
  obtain ⟨j,mark,o,full,_,_,_,_,⟨T,probe,_⟩,_⟩ := (fixed _ _ _).mpr cell
  have col (x : X) : L x o j :=
    (fixed _ _ _).mp ⟨j,mark,o,full,(contact_neutral full probe j x).2⟩
  obtain ⟨x,xi⟩ := u
  obtain ⟨y,ye⟩ := unit
  exact am_trans (single (xi o) (col x)) (single (col y) (ye o))

/-- The mark cannot be the output of its own contact.
    Otherwise some constant row is constant at its own name. -/
theorem contact_forbid (fixed : ∀ x y z, RecoverSecond L x y z ↔ L x y z)
    (single : ∀ {x y u v}, L x y u → L x y v → SameRow (Links L) u v)
    (unit : hs_unit L e) (loop : Links L e e)
    (rot : hs_perp_motion (Links L) R) (ui : hs_unit L i) : ¬ L e e i := by
  intro h
  obtain ⟨z,b,ez,zb⟩ := loop.elim id id
  have ze := am_trans (single ez h) (contact_name fixed single unit loop ui)
  have be := contact_name fixed single unit loop (show hs_unit L b from ⟨z,zb⟩)
  have bb : ConstantRow L b b := fun t =>
    contact_replace fixed (am_trans ze (am_rev be)) (zb t)
  obtain ⟨u,bu⟩ := rot.1.left b
  exact rot.2 b u bu b am_unit (.inl ⟨b,b,bb u,bb⟩)

/-- Inclusion between the readings forces silence on the other
    direction even before the transverse cover has been established. -/
theorem contact_silent (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (run : Contact.Reproduce Q e) (row : SameRow Q i e)
    (axis : CalAxis (Contact.Agree Q) i a) : sx_quiet Q f a := by
  intro t ft at'
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have incl := axis.resolve_left (fun full => (contact_full sym zero rot).mp full t at')
  have same : Contact.Agree Q i t o := by
    intro u iu
    have eu := total_aligned_flip (am_along (total_aligned_flip (frame_direction.mp iu)) row)
    have quiet := hs_axis_quiet sym rot fe zero
      (hs_closure_axes zero sym (repeat_closure sym loop run)) off eu
    exact ⟨fun h => (quiet t ft (sym _ _ h)).elim,fun h => (zero u h).elim⟩
  exact zero a ((incl t o same a (.inl (fun _ => Iff.rfl))).mp (sym _ _ at'))

theorem contact_both (sym : ∀ x y, Q x y → Q y x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (read : Contact.Agree Q e x y) (fx : sx_quiet Q f x) (fy : sx_quiet Q f y) :
    SameRow Q x y :=
  both x y read ((frame_directional sym).mpr (fun t ft =>
    ⟨fun h => (fx t ft h).elim,fun h => (fy t ft h).elim⟩))

theorem contact_equal (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (quiet : sx_quiet Q f a) (hit : Q a e) : SameRow Q a e :=
  contact_both sym both ((frame_directional sym).mpr (rb_shift_meet sym hit loop)) quiet
    (fun t ft et => rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et))

#print axioms contact_sym
#print axioms contact_name
#print axioms contact_forbid
#print axioms contact_silent
#print axioms contact_both
#print axioms contact_equal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

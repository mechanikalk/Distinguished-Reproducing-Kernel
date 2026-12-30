import RHEarlyConjSilent
import RHEarlyAction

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


/-- The transverse reference has the same unit test. Every live
    test in its direction is reached by moving a reference test
    through the perpendicular motion. -/
theorem early_transverse_agree (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (m : Contact.Match Q f x f y) : Same Q f x y := by
  intro t ft
  obtain ⟨u,tu⟩ := rot.1.left t
  have eu := (ir_aligned rot.1 fe tu).mp (rw_align ft)
  rcases contact_reach sym loop run eu with z|⟨H,_,p,h⟩
  · have blank := (rot.1.origin tu).mpr z
    exact ⟨fun q => (blank x (sym _ _ q)).elim,fun q => (blank y (sym _ _ q)).elim⟩
  have ht : ir_push (fun i j => R j i) H f t := ⟨e,u,fe,tu,h⟩
  have hit := m _ _ (repeat_paired.mpr (ir_pair rot.1.flip p)) t t ht ht
  exact ⟨fun q => sym _ _ (hit.mp (sym _ _ q)),fun q => sym _ _ (hit.mpr (sym _ _ q))⟩

/-- Along the unit direction every point contacting e reads
    exactly the same values as e itself. -/
theorem early_unit_match (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (xe : Q x e) (ea : Contact.A Q e a) :
    Contact.Match Q x a e a := by
  have run := ((raw_whole sym loop).mp whole).1
  rcases contact_reach sym loop run (frame_direction.mp ea) with z|⟨_,_,h,k⟩
  · exact fun _ _ _ i j _ _ =>
      ⟨fun q => (z i (sym _ _ q)).elim,fun q => (z j (sym _ _ q)).elim⟩
  have read := (raw_contact sym loop whole x e).mp xe
  exact raw_second read.2.1 (rb_shift_back (sc_swap sym h)) k k

/-- At any contact of e, the reading of a cell is precisely the
    reference representative of its second input in that direction. -/
theorem early_contact_read (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (xe : Q x e) (ea : Contact.A Q e a) : RawRead Q e x y a ↔ Same Q x y a := by
  have run := ((raw_whole sym loop).mp whole).1
  have unit := early_unit_match sym loop whole xe ea
  constructor
  · intro read t xt
    have m := raw_chain read.2.1 (raw_flip unit)
    have test (nt : ¬ Origin Q t) : Q y t ↔ Q a t := by
      obtain ⟨_,_,p,h⟩ := early_line_motion sym loop zero rot fe run cover xe (rw_align xt) nt
      have eq := m _ _ (repeat_paired.mpr p) t t h h
      exact ⟨fun q => sym _ _ (eq.mp (sym _ _ q)),fun q => sym _ _ (eq.mpr (sym _ _ q))⟩
    exact ⟨fun q => (test (fun z => z y (sym _ _ q))).mp q,
      fun q => (test (fun z => z a (sym _ _ q))).mpr q⟩
  intro same
  apply raw_of_match sym loop run ea
  intro H G p i j xi ej
  have along := ((repeat_paired.mp p).1.2.2 xi x).mp am_unit
  exact (hs_read_aligned sym same along).trans (unit H G p i j xi ej)

#print axioms early_transverse_agree
#print axioms early_unit_match
#print axioms early_contact_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

import RHReadingReturn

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


/-- On the reference direction agreement at all reachable tests
    fixes the full row, even if its name need not be unique. -/
theorem raw_unique (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (l : RawRead Q e x y a) (r : RawRead Q e x y b) :
    Contact.Row Q a b := by
  have same := raw_agree sym loop run (raw_chain (raw_flip l.2.1) r.2.1)
  rcases contact_reach sym loop run (frame_direction.mp l.1) with za|⟨_,_,p,h⟩
  · rcases contact_reach sym loop run (frame_direction.mp r.1) with zb|⟨_,_,p,h⟩
    · exact fun t => ⟨fun q => (za t q).elim,fun q => (zb t q).elim⟩
    obtain ⟨t,et⟩ := p.2.1.1 e
    have along := frame_direction.mpr ((p.2.1.2.2 et e).mp am_unit)
    exact (za t ((same t along).mpr ((p.2.2 h et).mp loop))).elim
  obtain ⟨t,et⟩ := p.2.1.1 e
  have along := frame_direction.mpr ((p.2.1.2.2 et e).mp am_unit)
  have live := (p.2.2 h et).mp loop
  have ab := total_aligned_flip ((p.1.2.2 h b).mp (total_aligned_flip (frame_direction.mp r.1)))
  exact ge_touch ab live ((same t along).mp live)

/-- Reversing a cell reverses its reading by the same operation on
    the reference direction. The operation squares to the identity
    on rows. No scalar involution is supplied. -/
theorem raw_involution (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ea : Contact.A Q e a) :
    ∃ b, RawRead Q e a e b ∧ RawRead Q e b e a ∧
      ∀ x y, RawRead Q e x y a ↔ RawRead Q e y x b := by
  obtain ⟨b,ab⟩ := raw_axis_total sym loop run ea (.inl (fun _ => Iff.rfl))
  have ba := raw_of_match sym loop run ea (raw_flip (raw_transpose sym ab.2.1))
  exact ⟨b,ab,ba,fun _ _ =>
    ⟨fun h => raw_of_match sym loop run ab.1 (raw_chain (raw_transpose sym h.2.1) ab.2.1),
      fun h => raw_of_match sym loop run ea (raw_chain (raw_transpose sym h.2.1) ba.2.1)⟩⟩

/-- Requiring all cells to return entails the old representative
    requirement. Only cells with the mark in the first slot are used. -/
theorem raw_projection (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (all : WholeReading Q e) (x : X) :
    ∃ a, Contact.A Q e a ∧ Contact.Agree Q e x a := by
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp all
  obtain ⟨a,h⟩ := total e x
  exact ⟨a,h.1,raw_agree sym loop run h.2.1⟩

/-- The original contact relation is the exact unit fibre of the
    returned table, before any choice of coordinates. -/
theorem raw_contact (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (all : WholeReading Q e) (x y : X) : Q x y ↔ RawRead Q e x y e := by
  have read (a : X) (h : RawRead Q e x y a) : Q x y ↔ Q e a :=
    h.2.1 Eq Eq (repeat_paired.mpr (sc_refl Q)) x e rfl rfl
  refine ⟨?_,fun h => (read e h).mpr loop⟩
  intro hit
  obtain ⟨run,total⟩ := (raw_whole sym loop).mp all
  obtain ⟨a,h⟩ := total x y
  have same := ge_touch (frame_direction.mp h.1) loop (sym _ _ ((read a h).mp hit))
  apply raw_of_match sym loop run (.inl (fun _ => Iff.rfl))
  exact fun _ _ p _ j xi ej => (h.2.1 _ _ p _ j xi ej).trans (rw_column sym same).symm

#print axioms raw_unique
#print axioms raw_involution
#print axioms raw_projection
#print axioms raw_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

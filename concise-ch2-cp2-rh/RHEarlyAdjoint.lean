import RHReadingUnit
import RHContactMotion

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


/-- Renaming an output within its row leaves the reported reading intact. -/
theorem early_rename (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (r : RawRead Q e x y a) (ab : SameRow Q a b) :
    RawRead Q e x y b := by
  apply raw_of_match sym loop run (frame_direction.mpr (am_along (frame_direction.mp r.1) ab))
  exact fun _ _ p _ _ xi ej => (r.2.1 _ _ p _ _ xi ej).trans (rw_column sym ab)

/-- Apply the inverse first change to the two reference cells.
    Their shared hit identifies the reading with the preimage under
    the second change. The changes need not commute. -/
theorem early_adjoint (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (p : sc_pair Q H G) (ea : H e a) (be : G b e) :
    RawRead Q e a e b := by
  have dir := (p.1.2.2 ea e).mp am_unit
  obtain ⟨z,read⟩ := raw_axis_total sym loop run (frame_direction.mpr dir)
    (.inl (fun _ => Iff.rfl))
  obtain ⟨j,je⟩ := p.1.2.1 e
  have jz := (read.2.1 _ _ (repeat_paired.mpr (rb_shift_back p)) e j ea je).mp loop
  have jb := (p.2.2 je be).mpr loop
  have zb := (p.2.1.2.2 be z).mpr (total_aligned_flip (frame_direction.mp read.1))
  exact early_rename sym loop run read (ge_touch zb (sym _ _ jz) (sym _ _ jb))

theorem early_reflect (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (off : ¬ ∀ y, Contact.A Q e y) (p : pmv_pair Q H G) : sc_pair Q H G :=
  rw_motion_reflect sym (fun a => hs_closure_axes zero sym (repeat_closure sym loop run) a)
    (fun h => off (fun _ => frame_direction.mpr (h _))) p

/-- The adjoint graph used by the original arithmetic is the unit
    column of the reading, restricted to its reference direction. -/
theorem early_star_iff (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (off : ¬ ∀ y, Contact.A Q e y) :
    am_star Q e o a b ↔ Contact.A Q e a ∧ RawRead Q e a e b := by
  constructor
  · rintro (⟨ao,bo⟩|⟨H,G,p,ea,be⟩)
    · have za : Origin Q a := fun t h => zero t ((ao t).mp h)
      have zb : Origin Q b := fun t h => zero t ((bo t).mp h)
      refine ⟨.inr (fun ⟨t,_,q⟩ => za t q),.inr (fun ⟨t,_,q⟩ => zb t q),?_,.inl zb⟩
      intro H G pair i j ai _
      have zi := (sc_origin (repeat_paired.mp pair) ai).mp za
      exact ⟨fun h => (zi e h).elim,fun h => (zb j (sym _ _ h)).elim⟩
    have q := early_reflect sym loop run zero off p
    exact ⟨frame_direction.mpr ((q.1.2.2 ea e).mp am_unit),early_adjoint sym loop run q ea be⟩
  rintro ⟨ea,r⟩
  rcases contact_reach sym loop run (frame_direction.mp ea) with za|⟨_,_,p,h⟩
  · have zb : Origin Q b := by
      rcases r.2.2 with z|⟨_,_,i,q,ai,ie⟩
      · exact z
      exact ((sc_origin (repeat_paired.mp q) ai).mp za e ie).elim
    have row {u} (z : Origin Q u) : SameRow Q u o :=
      fun t => ⟨fun g => (z t g).elim,fun g => (zero t g).elim⟩
    exact .inl ⟨row za,row zb⟩
  obtain ⟨j,je⟩ := p.2.1.2.1 e
  have jb := raw_unique sym loop run (early_adjoint sym loop run p h je) r
  obtain ⟨_,q,sat⟩ := ge_saturate (rb_shift_back (sc_swap sym p))
  exact .inr ⟨_,_,pmv_of (sc_swap sym (rb_shift_back q)),h,sat _ _ _ je jb⟩

#print axioms early_rename
#print axioms early_adjoint
#print axioms early_reflect
#print axioms early_star_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

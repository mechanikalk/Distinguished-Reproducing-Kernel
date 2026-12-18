import RHReadingGeometry
import RHReadingSplitMarks
import RHReadingSplitTotal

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


open Concise.ClaudeModel Concise.ClaudeModel.Fld
open Concise.FieldModel.Euclid (Complex)

/-- One and the same exact return holds at every cell of the
    bilinear plane, even though it fails the older solution test. -/
theorem split_whole : WholeReading (Split.bilinear (F := Complex)) pe :=
  (raw_whole Split.symmetric Split.loop).mpr ⟨Split.run,Split.total⟩

/-- In this plane the two orders are indistinguishable by every
    paired test. -/
theorem split_symmetric (x y : Pt Complex) : Contact.Match Split.bilinear x y y x := by
  have eq : (y.1 * x.1 + y.2 * x.2,𝟘) = (x.1 * y.1 + x.2 * y.2,𝟘) :=
    pair_eq (by fring) rfl
  have r := Split.value y x
  rw [eq] at r
  exact raw_chain (Split.value x y).2.1 (raw_flip r.2.1)

/-- The unit reads a live contact and the diagonal reads a blank on
    the same point. This failure can be observed inside the table. -/
theorem split_diagonal :
    let Q := Split.bilinear (F := Complex)
    ∃ x a, RawRead Q pe x pe pe ∧ RawRead Q pe x x a ∧ Origin Q a ∧ ¬ Origin Q x := by
  obtain ⟨i,sq⟩ := Split.squares (-𝟙)
  obtain ⟨x,hit,miss⟩ := Split.isotropic i sq
  obtain ⟨a,d⟩ := Split.total x x
  refine ⟨x,a,(raw_contact Split.symmetric Split.loop split_whole x pe).mp hit,d,?_,
    fun z => z pe hit⟩
  rcases d.2.2 with blank|⟨_,_,t,p,xt,tx⟩
  · exact blank
  have dir := (p.1.2.2 xt x).mp (.inl (fun _ => Iff.rfl))
  exact (miss t (frame_direction.mp dir) (Split.symmetric _ _ tx)).elim

/-- All positive tests and both obstructions refer to the same Q.
    The old geometric condition fails for every possible unit. -/
theorem split_obstruction :
    let Q := Split.bilinear (F := Complex)
    WholeReading Q pe ∧ Contact.Return (RawRead Q pe) (RawRead Q pe) ∧
    (∀ x y, Q x y ↔ RawRead Q pe x y pe) ∧
    (∀ x y, Contact.Match Q x y y x) ∧
    (∃ x a, RawRead Q pe x pe pe ∧ RawRead Q pe x x a ∧ Origin Q a ∧ ¬ Origin Q x) ∧
    ¬ DirectionTests Q pe ∧ (∀ e, ¬ ∃ K L, rax_solution Q e K L) ∧
    ¬ Concise.ContactInput.datum Q :=
  ⟨split_whole,((raw_return Split.symmetric Split.loop).mp Split.run).2,
    raw_contact Split.symmetric Split.loop split_whole,split_symmetric,
    split_diagonal,Split.no_directions,Split.no_mark,Split.no_datum⟩

#print axioms split_whole
#print axioms split_symmetric
#print axioms split_diagonal
#print axioms split_obstruction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

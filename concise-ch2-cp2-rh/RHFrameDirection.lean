import Directions
import RHFrameReading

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- The direction in (4) includes every name of a point. -/
theorem frame_direction : Contact.A Q k x ↔ Aligned Q k x := by
  constructor
  · rintro (same|apart)
    · exact ⟨k,.inl rfl,fun t => (same t).symm⟩
    exact ⟨x,.inr apart,fun _ => Iff.rfl⟩
  rintro ⟨z,rfl|apart,row⟩
  · exact .inl (fun t => (row t).symm)
  exact .inr (fun ⟨t,kt,xt⟩ => apart ⟨t,kt,(row t).mpr xt⟩)

/-- Symmetry lets a repeated name be substituted in the second slot. -/
theorem frame_directional (sym : ∀ a b, Q a b → Q b a) :
    Contact.Agree Q k x y ↔ Same Q k x y := by
  constructor
  · exact fun h t r => h t (frame_direction.mpr ⟨t,r,fun _ => Iff.rfl⟩)
  intro h t a
  obtain ⟨z,r,row⟩ := frame_direction.mp a
  have eq (b : X) : Q b z ↔ Q b t :=
    ⟨fun bz => sym t b ((row b).mp (sym b z bz)),fun bt => sym z b ((row b).mpr (sym b t bt))⟩
  exact (eq x).symm.trans ((h z r).trans (eq y))

/-- Two nonblank directions suffice. Every nonblank direction
    on its own misses a distinction. A blank reference would
    include the entire table and therefore cannot count. -/
theorem two_directions (h : Concise.ContactInput.datum Q) :
    (∃ e f, ¬ Origin Q e ∧ ¬ Origin Q f ∧ ∀ x y,
      Contact.Row Q x y ↔ Contact.Agree Q e x y ∧ Contact.Agree Q f x y) ∧
    (∀ k, ¬ Origin Q k → ∃ x y, Contact.Agree Q k x y ∧ ¬ Contact.Row Q x y) := by
  obtain ⟨e,o,M,fr,row⟩ := sgl_literal.mp h
  obtain ⟨_,f,D,P,w⟩ := frame_history_mark fr ((frame_row_iff fr).mp row)
  have zero := ra_origin w
  have ne : ¬ Origin Q e := fun z => am_one_live w (fun t =>
    ⟨fun et => (z t et).elim,fun ot => (zero t ot).elim⟩)
  refine ⟨⟨e,f,ne,af_live w,?_⟩,?_⟩
  · intro x y
    exact ⟨fun r => ⟨(Contact.whole Q x y).mp r e,(Contact.whole Q x y).mp r f⟩,
      fun p => av_separate w ((frame_directional fr.1).mp p.1) ((frame_directional fr.1).mp p.2)⟩
  intro k nk
  obtain ⟨l,nl,_,quiet⟩ := af_partner w nk
  exact ⟨l,o,(frame_directional fr.1).mpr (fun t rt =>
    ⟨fun lt => (quiet t rt lt).elim,fun ot => (zero t ot).elim⟩),
    fun eq => nl (fun t lt => zero t ((eq t).mp lt))⟩

/-- All directions before the shift, two after it. -/
theorem directions_after (h : Concise.ContactInput.datum Q) :
    ∃ e f, FrameUnit Q e ∧ ∀ x y u v, FrameShift Q e x u → FrameShift Q e y v →
      ((∀ k, Contact.Agree Q k x y) ↔ Contact.Agree Q e u v ∧ Contact.Agree Q f u v) := by
  obtain ⟨_,_,_,fr,_⟩ := sgl_literal.mp h
  obtain ⟨e,f,unit,_,keep⟩ := frame_readings h
  refine ⟨e,f,unit,?_⟩
  intro x y u v xu yv
  exact (Contact.whole Q x y).symm.trans ((keep x y u v xu yv).trans
    (and_congr (frame_directional fr.1).symm (frame_directional fr.1).symm))

#print axioms frame_direction
#print axioms frame_directional
#print axioms two_directions
#print axioms directions_after
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

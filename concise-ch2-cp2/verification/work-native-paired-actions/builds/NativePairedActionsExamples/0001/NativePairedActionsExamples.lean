import NativePairedActionsReading
import NativePairedActionsSparse
import NativePairedActionsAlternative

/-! Starting with any datum, deletion preserves the observations while changing the unmeasured cells. Removing the cubic response preserves the motions but fails calibration. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem sparse_example (d : Datum K e f o) :
    let J := Sparse K o
    SameObservations K J ∧ (∀ M N, Action K o M N ↔ Action J o M N) ∧
    Input J e f o ∧ Occupied J e o ∧ (∀ z, ¬ J e o z) ∧ ¬ Rebuilds J e f o ∧
    Agree K (Reply J e f o) := by
  have r : Agree K (Reread (Sparse K o)) := fun x y z =>
    (datum_fixed d x y z).trans (reread_under (sparse_edges d) (sparse_rows d) x y z)
  have h : Input (Sparse K o) e f o := input_iff.mpr
    ⟨⟨sparse_frame d,o,sparse_row d⟩,fun x y z k => (r x y z).mp k.1⟩
  refine ⟨sparse_observations d,sparse_actions d,h,h.1.occupied.mpr (sparse_visible d),
    sparse_gap d,?_,fun x y z => (r x y z).trans (h.reply x y z).symm⟩
  intro t
  obtain ⟨z,c⟩ := h.full.mp t e o
  exact sparse_gap d z c

theorem first_example (d : Datum K e f o) :
    let J := Projective.form (KernelEdges K) e true
    SameObservations K J ∧ (∀ M N, Action K o M N ↔ Action J o M N) ∧
    Frame J e f o ∧ (∀ x y, ∃ z, J x y z) ∧ Occupied J e o ∧
    Agree K (Reread J) ∧ ¬ Input J e f o := by
  have t := first_observations (pencil_data_iff.mpr d)
  have l : ∀ x y, ∃ z, Projective.form (KernelEdges K) e true x y z := by
    intro x y
    obtain ⟨_,_,w,_⟩ := form_value d.spine true x y
    exact ⟨_,w⟩
  refine ⟨t,first_actions d,first_frame d,l,(first_frame d).occupied.mpr (visible_of_total l),
    fun x y z => (datum_fixed d x y z).trans (reread_under t.incidence t.labels x y z),?_⟩
  intro h
  exact first_not_data d.spine d.anchor e f o
    (pencil_data_iff.mpr (rebuilds_iff.mp (h.full.mpr l)))

#print axioms sparse_example
#print axioms first_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired

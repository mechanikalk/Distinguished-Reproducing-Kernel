import EscapeListing
import EscapeVeto
import EscapeCell

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
namespace Escape

open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Escape
open Probes (Entries)
open ContactsTest (ColumnWitness Columns UnitStreams)

variable {P : Pt Extension → Pt Extension → Prop}

theorem missed_pair (eq : Equivalent Q P) :
    ∃ x y, Radial P pe x ∧ Radial P pe y ∧ P x y ∧
      ∀ U, PairedRun P pe pf U → ¬ Intersects P pe U x ∧ ¬ Intersects P pe U y := by
  obtain ⟨_,_,k,a,b,h,mx,my⟩ := missed_contact P eq
  refine ⟨_,k,a.radial,b.radial,h,?_⟩
  rintro U ⟨i,gi,pr,speed,live⟩
  have src : Source P pe U := ⟨⟨i,gi,pr⟩,speed,ContactsTest.paired_live live⟩
  exact ⟨fun z => mx ⟨_,src,z⟩,fun z => my ⟨_,src,z⟩⟩

theorem model_edges :
    Equivalent Q (Links (Entries (compactPoint (F:=Extension)))) := by
  have g := function_gap.1
  exact fun x y => ((model_return Extension).2 x y).trans (or_congr (g.edges x y) (g.edges y x))

theorem all_rows_fail :
    let K := Entries (compactPoint (F:=Extension))
    let P := Links K
    ∃ U, PairedRun P pe pf U ∧ (∀ x, ¬ Intersects P pe U x) ∧
      (∀ y a, ¬ ReplyAt K pe U y a) ∧ ∀ x y, ¬ Replayed K pe pf x y := by
  intro K P
  obtain ⟨U,run,miss⟩ := escape_run model_edges
  have no (y a : Pt Extension) : ¬ ReplyAt K pe U y a :=
    fun ⟨z,h,_⟩ => miss z h
  refine ⟨U,run,miss,no,?_⟩
  intro x y v
  obtain ⟨b,only⟩ := v.2 U run
  exact no x b ((only b).mpr rfl)

#print axioms missed_pair
#print axioms model_edges
#print axioms all_rows_fail
end Escape
end Concise.FieldModel

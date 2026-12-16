import Construction
import History

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

/-- The constructed example needs no change of names. A first
    productive reply exists. All later endpoints restart and read
    the equivalence between the datum and the occupied-row response. -/
theorem hs_response_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      Concise.ContactInput.datum Q ∧ hs_ongoing Q e K L ∧ hs_response Q ∧
      (∃ A, FullReply K A) ∧
      ∀ A, FullReply K A → ∀ U V T,
        hs_course A (hs_dual A) (Concise.ContactInput.datum Q ↔ hs_response Q) U V T →
        hs_ongoing Q e U V ∧ hs_member U V (hs_ongoing Q e K L) ∧ hs_member U V T := by
  obtain ⟨X,Q,e,K,L,s,sep⟩ := hs_separated_entry
  have pin : DistinctAxis Q e := fun {_ _} _ row => sep _ _ row
  have input := hs_exact_criterion.mpr ⟨e,K,L,s,pin⟩
  have cont := hs_course_continue s pin (hs_compact_thin s sep)
  have ready := (cont True K L True hs_course_start).2.2.2.2.1
  refine ⟨X,Q,e,K,L,input,cont,hs_response_iff.mp input,ready,?_⟩
  intro A run U V T path
  obtain ⟨restart,stored,read⟩ := hs_later cont (hs_after_reply run path)
  exact ⟨restart,stored,read.mpr hs_response_iff⟩

#print axioms hs_response_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

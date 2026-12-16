import ReturnEntry
import ActionFold
import ActionDepth
import ActionGraph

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
open Probes (Entries)
open MotionTest RankTest SymmetryTest ReflectionTest OrbitTest ExtensionTest
open SymReturn ActionFrame
namespace Euclid

/- A completely evaluable table can pass the first three clauses
   and every finite cutoff. No change of frame repairs the fourth. -/
theorem no_frame :
    let G := compactPoint (F:=Complex)
    let K := Entries G
    let P := Links K
    Focus K pe po ∧ RawSwap K pe pf ∧ OrbitEquation K pe pf po ∧ Branches K ∧
    (∃ U, MotionTest.Trace P pe U ∧ (∀ k, Mark P pe k → Agree K (PrefixRedo K pe U k)) ∧
      (∀ A : Prop, VerifiedBit (Redo K pe U) A ↔ A) ∧
      ¬ ∃ x y, Links (Redo K pe U) x y) ∧
    ¬ ∃ e f o, Active K e f o := by
  intro G K P
  obtain ⟨sep,_,U,read,finite,cell,receipt,_⟩ := singleton_membership
  obtain ⟨_,cp⟩ := sep.2.1
  have r := (ReflectionExamples.model_frame Complex).1
  have tr := (readout_iff G r).mp read
  have bad : ¬ ∃ x y, Links (Redo K pe U) x y := by
    rintro ⟨_,_,q⟩
    have same := back_on_hit r cp read (link_hit r q)
    have z := (cell po pe pe).mp ((same _ _ _).mp (r.1.1 pe))
    exact r.spine.unit (z.2.1.symm ▸ r.spine.origin)
  refine ⟨focus_of_copy r cp,r.rawSwap,r.2,of_function G,
    ⟨U,tr,fun k m => (finite k m).1,receipt,bad⟩,?_⟩
  rintro ⟨e,_,_,a⟩
  have u := (active_frame.mp a).1
  have eq := (u.unit_only pe).mp ((r.source.unit_only pe).mpr rfl)
  subst e
  exact bad (a.2.2.2 U tr)

theorem recorded_criterion :
    let result := ∀ {X : Type} {e f o : X} (K : X → X → X → Prop),
      Active K e f o ↔ ReturnsAt K e f o ∧ Fibres.Meets (Links K) e f
    VerifiedBit (Entries (compactPoint (F:=Complex))) result ∧
    VerifiedBit constructedTable result ∧
    ∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T →
      (∃ R a b c, RealizesKernel R a b c T) → VerifiedBit T result := by
  intro result
  have h : result := @ActionFrame.criterion
  exact ⟨((ReflectionExamples.model_frame Complex).1.source.verified _).mpr h,
    verify_proof _ h, record_in_solutions _ h⟩

#print axioms no_frame
#print axioms recorded_criterion
end Euclid
end Concise.FieldModel

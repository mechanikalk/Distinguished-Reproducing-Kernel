import EdgeSelection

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
open Driven EdgeTest
namespace Euclid


/- Even a function graph with every path and finite return does
   not gain persistence merely by recording proved propositions. -/
theorem failed_edges :
    let G := compactPoint (F:=Complex)
    let K := Entries G
    let P := Links K
    Reports K pe po ∧ LocalEdges K pe pf ∧ OrbitEquation K pe pf po ∧
    (∀ x a b c, Runs K x a b c) ∧
    (∃ U, Script P pe U ∧
      (∀ k, Mark P pe k → Agree K (PrefixRedo K pe U k) ∧ VisibleMotion (PrefixRedo K pe U k)) ∧
      let S := Redo K pe U
      (∀ x y z, S x y z ↔ x=po ∧ y=po ∧ z=pe) ∧
      (∀ A : Prop, VerifiedBit S A ↔ A) ∧ (¬ ∃ x y, Links S x y) ∧ ¬ VisibleMotion S) ∧
    ¬ ∃ e f o, EdgeDatum K e f o := by
  intro G K P
  obtain ⟨h,s,g,t,_,bad⟩ := failed_script
  obtain ⟨a,b⟩ := (prior_iff g).mpr ⟨h,s⟩
  obtain ⟨sep,_,U,read,finite,cell,receipt,_⟩ := singleton_membership
  obtain ⟨_,cp⟩ := sep.2.1
  have r := (ReflectionExamples.model_frame Complex).1
  have tr := (readout_iff G r).mp read
  have sc : Script P pe U := ⟨tr.1,tr.2.1⟩
  have loss : ¬ ∃ z, Intersects P pe U z := by
    intro hit
    have same := back_on_hit r cp read hit
    have z := (cell po pe pe).mp ((same _ _ _).mp (r.1.1 pe))
    exact r.spine.unit (z.2.1.symm ▸ r.spine.origin)
  refine ⟨a,b,g,t,⟨U,sc,?_,cell,receipt,?_,fun v => loss (motion_hit r v)⟩,
    fun ⟨e,f,o,p⟩ => bad ⟨e,f,o,EdgeTest.feedback.mp p⟩⟩
  · intro k m
    have eq := (finite k m).1
    exact ⟨eq,visible_along eq (visible_mirror r sc)⟩
  rintro ⟨_,_,q⟩
  exact loss (link_hit r q)

theorem recorded_edges :
    let result := ∀ {X : Type} {e f o : X} (K : X → X → X → Prop),
      EdgeDatum K e f o ↔ ReturnsAt K e f o ∧ Fibres.Meets (Links K) e f ∧
        ∀ U, Script (Links K) e U → Agree K (Redo K e U)
    VerifiedBit (Entries (compactPoint (F:=Complex))) result ∧
    VerifiedBit constructedTable result ∧
    ∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T →
      (∃ R a b c, RealizesKernel R a b c T) → VerifiedBit T result := by
  intro result
  have h : result := @EdgeTest.criterion
  exact ⟨((ReflectionExamples.model_frame Complex).1.source.verified _).mpr h,
    verify_proof _ h, record_in_solutions _ h⟩

#print axioms failed_edges
#print axioms recorded_edges
end Euclid
end Concise.FieldModel

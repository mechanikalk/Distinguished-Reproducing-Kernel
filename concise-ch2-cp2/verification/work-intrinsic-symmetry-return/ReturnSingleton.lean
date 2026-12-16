import SurvivalEntry
import ReturnTrace
import ReturnInvariant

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
open Survival SymReturn
namespace Euclid

/- A truth receipt only uses the origin and its diagonal output.
   The one surviving triple suffices for every such receipt, even
   though its output cannot be used in any new comparison. -/
theorem singleton_membership :
    let G := compactPoint (F:=Complex)
    let K := Entries G
    let P := Links K
    Separation ∧ Coupled K ∧
    ∃ U, RankTest.Readout G pe po U ∧
      (∀ k, Mark P pe k → Agree K (PrefixRedo K pe U k) ∧ Coupled (PrefixRedo K pe U k)) ∧
      let S := Redo K pe U
      (∀ x y z, S x y z ↔ x=po ∧ y=po ∧ z=pe) ∧
      (∀ A : Prop, VerifiedBit S A ↔ A) ∧ ReadsBit S True pe ∧ ReadsBit S False po ∧
      ¬ PointLogic S ∧ (¬ ∃ x y, S x y y) ∧
      (¬ ∃ x y z a b, S x y z ∧ (S z a b ∨ S a z b)) ∧
      (∀ j V, ¬ MotionTest.Trace (Links S) j V) ∧
      ∃ D, Covers D ∧ RigidMap D ∧ (∀ x y, D x y → D y x) ∧ D po po ∧ D pe pe ∧
        Transport S D ∧ Corresponds D S S ∧ ¬ Transport K D ∧ ¬ Corresponds D K K := by
  intro G K P
  obtain ⟨s,original,U,read,finite,cell,nc⟩ := singleton
  obtain ⟨t,cp⟩ := s.2.1
  have r := (ReflectionExamples.model_frame Complex).1
  let S := Redo K pe U
  have bad : ¬ Agree K S := fun h => nc ((coupled_iff G r cp read).mpr h)
  have miss : ¬ ∃ z, Intersects P pe U z := fun h => bad (back_on_hit r cp read h)
  have zero : Origin (Links S) po := fun _ edge => miss (link_hit r edge)
  have one : AtUnit S pe := ⟨po,zero,(cell _ _ _).mpr ⟨rfl,rfl,rfl⟩⟩
  have apart : ¬ AtUnit S po := by
    rintro ⟨x,_,v⟩
    exact r.spine.unit (((cell x x _).mp v).2.2 ▸ r.spine.origin)
  obtain ⟨D,cov,rig,inv,doo,dee,nt,no,test⟩ := common_test r cp
  have sym := test U read
  refine ⟨s,original,U,read,finite,cell,?_,⟨.inr one,⟨fun _ => one,fun _ => True.intro⟩⟩,
    ⟨.inl zero,⟨False.elim,apart⟩⟩,fun h => bad ((logic_iff G r cp read).mp h),
    fun h => bad ((repeat_iff G r cp read).mp h),fun h => bad ((reuse_iff G r cp read).mp h),
    fun _ _ h => miss (next_hit r h),D,cov,rig,inv,doo,dee,
    sym.1.mpr miss,sym.2.mpr miss,nt,no⟩
  intro A
  exact ⟨fun ⟨_,h,u⟩ => h.2.mpr u,fun p => ⟨pe,⟨.inr one,⟨fun _ => one,fun _ => p⟩⟩,one⟩⟩

#print axioms singleton_membership
end Euclid
end Concise.FieldModel

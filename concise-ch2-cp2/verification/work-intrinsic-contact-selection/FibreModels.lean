import FibreScaleSelection
import OrbitRiseModels

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.OrbitCases
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms
open NativeIncidencePlane (Origin)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed Continuity OrbitPlane OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Probes MotionTest Temperature Release PhaseGrowth

open ReversalAxis OrbitGrowth ScriptCheck
open OrbitTest SymmetryTest RankTest ReflectionTest MotionTest



open ReturnFibre

/-- The intrinsic one-fibre test, with no marks, detects precisely
    the mixed product and exact compact reproduction together. -/
theorem one_fibre (F : Type) [Fld F] :
    let K := Entries (compactPoint (F:=F))
    (∃ i j b d, K i i d ∧ K b b d ∧
      (∀ D, Corresponds D K K → Crosses K D → ∀ z, D i z → j=z) ∧
      (∀ D, Corresponds D K K → Crosses K D → ∀ z, D b z → b=z) ∧
      ¬ SameRow (Links K) i j ∧
      ∃ H, CentralMotion K H ∧ SquaresTo K H Eq ∧ H i j) ↔
    ∃ d : Pt F → Pt F, CycleForms.Compatible d := by
  intro K
  exact (match_iff (growing_pair F).1).trans (product_test F).symm

/-- On this table the common fixed-point obstruction is realized in
    a nonempty fibre preserved by every comparison reversal. The
    diagonal label is fixed too, and the signed partner and positive
    reproduction are retained. -/
theorem fixed_label_without_lift :
    ∃ (F : Type) (_ : Fld F),
      let K := Entries (compactPoint (F:=F))
      Separation F ∧ Range.Unique K ∧ Expands K K ∧ History.Continues K pe pf po ∧
      ∃ i j d, K i i d ∧ ¬ SameRow (Links K) i j ∧ HalfTurn (Links K) i j ∧
        (∀ D, Corresponds D K K → Crosses K D → ∀ z, D i z → j=z) ∧
        (∀ D, Corresponds D K K → Crosses K D → ∀ z, D d z → d=z) ∧
        (∀ D, Crosses K D → ∀ a b, D a b → (K a a d ↔ K b b d)) ∧
        (¬ ∃ b, K b b d ∧ ∀ D, Corresponds D K K → Crosses K D → ∀ z, D b z → b=z) ∧
        ¬ K pe pe d := by
  obtain ⟨F,inst,sep,uniq,_,g,h,_,grow,no,_⟩ := unbounded_without_cycle
  have r := sep.2.1
  obtain ⟨_,_,ad,ne⟩ := (grows_iff r).mp (grow _ _ _ r)
  obtain ⟨_,i,j,_,ij,s,ni,_⟩ := RankTest.direction_of_pair r.spine ad ne
  obtain ⟨d,_,ki,_⟩ := Release.rises r i
  obtain ⟨anti,diff,c⟩ := (sign_iff r).mpr ⟨ij,s,ni⟩
  have opp := half_of_sum r.spine s
  have fail : ¬ ∃ u v, Cycle.OrthogonalOutputs (Entries (compactPoint (F:=F))) u v := by
    intro test
    obtain ⟨a,t⟩ := (product_test F).mpr test
    exact no ⟨a,(dual_iff a).mpr t⟩
  exact ⟨F,inst,sep,uniq,g,h,i,j,d,ki,diff,opp,anti,label_fixed r ki,
    fun _ rev _ _ xy => fibre_invariant rev xy,
    fun lift => fail ((single_iff r ki anti diff c).mp lift),
    fun unit => fail ⟨i,j,sign_at_unit r ki unit anti opp⟩⟩

/-- Existence on the countable complex solution. The new symmetry
    test itself is recorded inside the table at the first step. -/
theorem recorded_match :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    let P := ∃ i j b d, K i i d ∧ K b b d ∧
      (∀ D, Corresponds D K K → Crosses K D → ∀ z, D i z → j=z) ∧
      (∀ D, Corresponds D K K → Crosses K D → ∀ z, D b z → b=z) ∧
      ¬ SameRow (Links K) i j ∧
      ∃ H, CentralMotion K H ∧ SquaresTo K H Eq ∧ H i j
    P ∧ VerifiedBit K P ∧ Range.Early K P := by
  intro K P
  have p : P := (one_fibre Euclid.Complex).mpr ⟨_,Euclid.complex_map⟩
  exact ⟨p,record_temperature _ p,early_complex _ p⟩

#print axioms one_fibre
#print axioms fixed_label_without_lift
#print axioms recorded_match
end Concise.FieldModel.OrbitCases

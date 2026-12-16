import OrbitRiseDual
import GrowthModel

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



/-- The same growth test is intrinsic, even when the returning marks
    are different from the coordinate marks of the model. -/
theorem mixed_iff (F : Type) [Fld F] {e f o : Pt F}
    (r : ReturnsAt (Entries (compactPoint (F:=F))) e f o) :
    let K := Entries (compactPoint (F:=F))
    (∀ S : Pt F → Prop, Release.Batch S → ∃ M x, Corresponds M K K ∧ Transport K M ∧
       M f x ∧ ∀ w, S w → ¬ SameRow (Links K) x w) ↔
    ∃ d : Pt F → Pt F, d pe ≠ po ∧
      ∀ v, (compact (d v) (boost pe (𝟘,pe))).2 = (boost v (compact (d pe) (𝟘,pe))).2 := by
  intro K
  apply ((grows_iff r).trans ((RankTest.cell_iff _ r).symm.trans (RankTest.model_asymmetry F))).trans
  constructor
  · intro h
    obtain ⟨d,ne,all⟩ := moved_shift h
    exact ⟨d,ne,fun v => congrArg Prod.snd (all v pe (𝟘,pe))⟩
  rintro ⟨d,ne,probe⟩
  obtain ⟨c,sk,all⟩ := (mixed_probe d).mp probe
  refine ⟨c,?_⟩
  intro fixed
  have zero := Modulus.skew_zero (fixed.symm.trans sk)
  apply ne
  rw [all,zero]
  exact pair_eq (zero_mul _) (zero_mul _)

/-- The step from unbounded growth to the
    complex-over-fixed-field conclusion is isolated by the boost test. -/
theorem selection_iff (F : Type) [Fld F] {e f o : Pt F}
    (r : ReturnsAt (Entries (compactPoint (F:=F))) e f o) :
    let K := Entries (compactPoint (F:=F))
    ComplexOverFixed F ↔ Boosts F ∧
    (∀ S : Pt F → Prop, Release.Batch S → ∃ M x, Corresponds M K K ∧ Transport K M ∧
       M f x ∧ ∀ w, S w → ¬ SameRow (Links K) x w) := by
  intro K
  exact (cell_selection F).trans
    (and_congr (cell_boosts F) ((RankTest.cell_iff _ r).trans (grows_iff r).symm))

/-- In the real model the complete transverse orbit has just two rows,
    at every returning set of marks, even under simultaneous motions. -/
theorem real_rows :
    let K := Entries (compactPoint (F:=Euclid.Line))
    ∀ e f o, ReturnsAt K e f o →
    ∃ D y, Corresponds D K K ∧ Transport K D ∧ D f y ∧ Links K y f ∧
      ¬ SameRow (Links K) y f ∧ ∀ M x, Corresponds M K K → M f x →
        SameRow (Links K) x f ∨ SameRow (Links K) x y := by
  intro K e f o r
  apply two_only r
  intro h
  obtain ⟨c,ne⟩ := (RankTest.model_asymmetry Euclid.Line).mp ((RankTest.cell_iff _ r).mpr h)
  exact ne (Euclid.stable c)

/-- The uniform finite-batch temperature test, continuing growth of the retained
    history, positive reproduction and unbounded orbit growth coexist
    with absence of any normalized mixed probe on one signed pair. -/
theorem unbounded_without_cycle :
    ∃ (D : Type) (_ : Fld D),
      let K := Entries (compactPoint (F:=D))
      Separation D ∧ Range.Unique K ∧ (∀ x, Range.Generated K x) ∧
      Expands K K ∧ History.Continues K pe pf po ∧
      (∀ S : Pt D → Prop, Release.Batch S →
        ∃ n, ∀ j, n ≤ j → ∀ A : Nat → Pt D → Prop, (∃ a, A 0 a) →
        (∀ k a b, A k a → K a a b → A (k+1) b) →
        ∃ m, A (j+2) m ∧ ∀ x, S x → ∃ w u, Weight K pe pf x 2 w ∧
          NativeIncidencePlane.Times (Links K) pe pf m w u ∧ NormBelow (Links K) pe pf pe u) ∧
      (∀ e f o, ReturnsAt K e f o →
        ∀ S : Pt D → Prop, Release.Batch S → ∃ M x, Corresponds M K K ∧ Transport K M ∧
          M f x ∧ ∀ w, S w → ¬ SameRow (Links K) x w) ∧
      (¬ ∃ d : Pt D → Pt D, (∀ v, (compact (d v) (boost pe (𝟘,pe))).2 =
        (boost v (compact (d pe) (𝟘,pe))).2) ∧
        (let C := compact (d pe); (C (C (C (C (𝟙,po))))).1 = 𝟙)) ∧
      ¬ Boosts D := by
  obtain ⟨D,inst,_,_,_,sep,_,_,no4,uniq,reach,tests⟩ := PhaseGrowth.bounded_six
  obtain ⟨w,r,_,_,_,⟨d,ne,all⟩,_⟩ := show Separation D from sep
  have grow (e f o : Pt D) (h : ReturnsAt (Entries compactPoint) e f o) :=
    (mixed_iff D h).mpr ⟨d,ne,fun v => congrArg Prod.snd (all v pe (𝟘,pe))⟩
  refine ⟨D,inst,sep,uniq,reach,Release.expands w (fun _ _ _ => Iff.rfl),
    History.persistence r,tests,grow,?_,?_⟩
  · rintro ⟨u,probe,path⟩
    exact no4 ((four_products_iff D).mpr ⟨u,(dual_iff u).mp ⟨probe,path⟩⟩)
  intro boosts
  have sel := (selection_iff D r).mpr ⟨boosts,grow _ _ _ r⟩
  have law := (model_growth D).mpr sel
  exact no4 ((four_table D).mpr ((steps_selection r).mp ((growth_iff r).mp law)).2)

theorem complex_both :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    Boosts Euclid.Complex ∧
    (∀ S : Pt Euclid.Complex → Prop, Release.Batch S → ∃ M x, Corresponds M K K ∧ Transport K M ∧
       M pf x ∧ ∀ w, S w → ¬ SameRow (Links K) x w) ∧
    ∃ d : Pt Euclid.Complex → Pt Euclid.Complex,
      (∀ v, (compact (d v) (boost pe (𝟘,pe))).2 = (boost v (compact (d pe) (𝟘,pe))).2) ∧
      (let C := compact (d pe); (C (C (C (C (𝟙,po))))).1 = 𝟙) := by
  intro K
  obtain ⟨b,g⟩ := (selection_iff _ (growing_pair Euclid.Complex).1).mp (complexification _ Euclid.stable)
  exact ⟨b,g,_,(dual_iff _).mpr Euclid.complex_map⟩

#print axioms mixed_iff
#print axioms selection_iff
#print axioms real_rows
#print axioms unbounded_without_cycle
#print axioms complex_both
end Concise.FieldModel.OrbitCases

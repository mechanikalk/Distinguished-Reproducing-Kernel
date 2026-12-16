import CycleBridge
import CycleCentre
import CycleChart
import CyclePowers
import RangeReal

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
open Driven EdgeTest Common
open Temperature Release
open ClaudeModel.CycleForms
variable {F : Type} [Fld F]

/-- Once the compact table and the mixed products agree, the second
    table is forced too, including its convention at a zero denominator. -/
theorem both_tables {d : Pt F → Pt F} (good : CycleForms.Compatible d) (x y : Pt F) :
    compactPoint (d x) (d y) = compactPoint x y ∧
    chartInv (kkMinus (up (d x)) (up (d y))) = chartInv (kkMinus (up x) (up y)) := by
  refine ⟨good.2 x y,?_⟩
  obtain ⟨a,sq,sk,all⟩ := (exact_iff d).mp good
  have eq : a*a† = 𝟙 := by rw [sk,mul_neg,sq,neg_neg]
  unfold kkMinus
  rw [hyperbolic_chart,hyperbolic_chart,all,all,h_sm_left,h_sm_right,← mulA a,eq,one_mul]

/-- This test is stated using homogeneous operators alone. J ranges over
    arbitrary functions. The model proof makes contact with the table. -/
theorem central_test (F : Type) [Fld F] :
    (∃ J : P3 F → P3 F, (∀ v x, J (boost v x) = boost v (J x)) ∧
      (∀ x, J (J x) = act (-𝟙) x)) ↔
      ∃ u v, Cycle.OrthogonalOutputs (Entries (compactPoint (F:=F))) u v := by
  refine Iff.trans ?_ (product_test F)
  constructor
  · rintro ⟨J,c⟩
    obtain ⟨a,_,_,good,_⟩ := (square_commutant J).mp c
    exact ⟨sm a,good⟩
  rintro ⟨d,good⟩
  obtain ⟨J,sq,comm,_⟩ := central_operator d good
  exact ⟨J,comm,sq⟩

theorem Euclid.complex_map : CycleForms.Compatible (sm (Cplx.i Euclid.Line)) :=
  (exact_iff _).mpr ⟨_,Cplx.i_sq Euclid.stable,Cplx.i_conj Euclid.stable,fun _ => rfl⟩

theorem Euclid.complex_products :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    WholeComparison K ∧ Range.Unique K ∧ PhaseDatum K pe pf po ∧
    (∃ u v, Cycle.OrthogonalOutputs K u v ∧ u ≠ v ∧
      ∀ x, (∃ y, Cycle.OrthogonalOutputs K x y) ↔ x = u ∨ x = v) ∧
    (∃ d : Pt Euclid.Complex → Pt Euclid.Complex, CycleForms.Compatible d) ∧
    (∃ A : (Pt Euclid.Complex → Euclid.Complex) → Euclid.Complex,
      Design.Positive A ∧ Design.AverageLaw compactPoint A ∧
      ∀ u v, A (fun z => kk u (up z) * kk (up z) v) = kk u v) := by
  intro K
  have good := Euclid.complex_map
  obtain ⟨u,v,p⟩ := (product_test Euclid.Complex).mp ⟨_,good⟩
  exact ⟨Euclid.radial_unique.1,Euclid.radial_unique.2.1,
    (product_phase _).mp ⟨_,good⟩,⟨u,v,p,Cycle.orientations Euclid.thermal.1 p⟩,
    ⟨_,good⟩,product_average _ good⟩

theorem no_real_products (fixed : ∀ a : F, a† = a) :
    (¬ ∃ d : Pt F → Pt F, CycleForms.Compatible d) ∧
    (¬ ∃ A : (Pt F → F) → F, Design.Positive A ∧ Design.AverageLaw compactPoint A) ∧
    (¬ ∃ u v, Cycle.OrthogonalOutputs (Entries (compactPoint (F:=F))) u v) := by
  have no : ¬ ∃ d : Pt F → Pt F, CycleForms.Compatible d := by
    rintro ⟨d,good⟩
    obtain ⟨a,sq,_⟩ := (exact_iff d).mp good
    exact Cplx.real_no_i fixed a sq
  refine ⟨no,?_,fun t => no ((product_test _).mpr t)⟩
  rintro ⟨A,pos,rep⟩
  exact real_no_reproduction fixed (Design.on_projective pos).linear ((Design.chart_iff pos).mp rep)

theorem Euclid.real_products :
    let K := Entries (compactPoint (F:=Euclid.Line))
    WholeComparison K ∧ Range.Unique K ∧
    (∀ v : Pt Euclid.Line, ∀ x y, hh (boost v x) y = hh x (boost v y)) ∧
    (∀ v : Pt Euclid.Line, ∀ x y, hh (compact v x) y = -(hh x (compact v y))) ∧
    (∀ v w : Pt Euclid.Line, ∀ x, compact v (compact w x) = act (-𝟙) (boost v (boost w x))) ∧
    (¬ ∃ d : Pt Euclid.Line → Pt Euclid.Line, CycleForms.Compatible d) ∧
    (¬ ∃ A : (Pt Euclid.Line → Euclid.Line) → Euclid.Line,
       Design.Positive A ∧ Design.AverageLaw compactPoint A) ∧
    (¬ ∃ u v, Cycle.OrthogonalOutputs K u v) := by
  intro K
  exact ⟨real_unique.1,real_unique.2.1,boost_self,compact_skew,same_direction_pair,
    no_real_products Euclid.stable⟩

theorem recorded_products :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    let claim := (∃ d : Pt Euclid.Complex → Pt Euclid.Complex, CycleForms.Compatible d) ∧
      (¬ ∃ d : Pt Euclid.Line → Pt Euclid.Line, CycleForms.Compatible d)
    VerifiedBit constructedTable claim ∧ VerifiedBit K claim ∧
      Range.Early constructedTable claim ∧ Range.Early K claim := by
  intro K claim
  have proof : claim := ⟨⟨_,Euclid.complex_map⟩,(no_real_products Euclid.stable).1⟩
  exact ⟨verify_proof _ proof,record_temperature _ proof,early_constructed _ proof,early_complex _ proof⟩

#print axioms both_tables
#print axioms central_test
#print axioms Euclid.complex_map
#print axioms Euclid.complex_products
#print axioms no_real_products
#print axioms Euclid.real_products
#print axioms recorded_products
end Concise.FieldModel

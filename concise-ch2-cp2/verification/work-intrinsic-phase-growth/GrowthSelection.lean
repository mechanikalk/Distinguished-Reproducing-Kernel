import GrowthCoordinates

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PhaseGrowth
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
variable {F X : Type} [Fld F]

/-- A positive average in the original affine chart. -/
def Reproducing (F : Type) [Fld F] :=
  ∃ A : (Pt F → F) → F, Design.Positive A ∧ Design.AverageLaw compactPoint A

theorem four_of_return (st : StableReturn (compactPoint (F:=F)) negPoint)
    (rep : Reproducing F) : SixPhase.FourRule F := by
  obtain ⟨A,p,a⟩ := rep
  exact (four_phase F).mpr (skew_unit ((stable_iff F).mp st)
    (Design.moved_scalar (Design.on_projective p) ((Design.chart_iff p).mp a)))

theorem from_coordinates {E : Type} [Fld E] (real : ∀ t : E, t†=t)
    {f : Cplx E → F} (iso : Coordinates f) :
    StableReturn (compactPoint (F:=F)) negPoint ∧ SixPhase.FourRule F := by
  obtain ⟨_,onto,_,one,_,times,neg,star⟩ := iso
  constructor
  · apply (stable_iff F).mpr
    intro z
    obtain ⟨u,rfl⟩ := onto z
    obtain ⟨a,sq⟩ := Cplx.norm_as_square real u
    refine ⟨f (Cplx.ofReal a),?_,?_⟩
    · rw [← star]
      exact congrArg f (Cplx.ext rfl neg_zero)
    rw [← star,← times,← times,Cplx.norm_eq,← sq]
    apply congrArg f
    apply Cplx.ext <;> dsimp only [Cplx.times,Cplx.ofReal] <;> fring
  apply (four_phase F).mpr
  refine ⟨f (Cplx.i E),?_⟩
  have q : Cplx.times (Cplx.i E) (Cplx.i E) = Cplx.opposite (Cplx.ofReal 𝟙) :=
    Cplx.i_sq real
  rw [← times,q,neg,one]

theorem from_four (st : StableReturn (compactPoint (F:=F)) negPoint)
    (four : SixPhase.FourRule F) : ComplexOverFixed F := by
  obtain ⟨i,sq⟩ := (four_phase F).mp four
  exact ⟨RealPart F,realField st,fun _ => rfl,joinParts i,coordinates_of_root st sq⟩

theorem complex_iff (F : Type) [Fld F] :
    ComplexOverFixed F ↔ StableReturn (compactPoint (F:=F)) negPoint ∧ Reproducing F := by
  constructor
  · rintro ⟨E,inst,real,f,iso⟩
    obtain ⟨st,four⟩ := from_coordinates real iso
    obtain ⟨A,p,h,_⟩ := four_average four
    exact ⟨st,A,p,h⟩
  exact fun h => from_four h.1 (four_of_return h.1 h.2)

/-- In the presence of stable transfer, even one asymmetric cell
    suffices. The original positive average can then be constructed. -/
theorem asymmetric_iff (F : Type) [Fld F] :
    ComplexOverFixed F ↔ StableReturn (compactPoint (F:=F)) negPoint ∧
      ∃ x y : Pt F, compactPoint x y ≠ compactPoint y x := by
  constructor
  · intro h
    obtain ⟨st,A,p,a⟩ := (complex_iff F).mp h
    exact ⟨st,(Design.forced_asymmetry p a).1⟩
  rintro ⟨st,h⟩
  exact from_four st ((four_phase F).mpr
    (skew_unit ((stable_iff F).mp st) ((RankTest.model_asymmetry F).mp h)))

theorem complexification (F : Type) [Fld F] (real : ∀ z : F, z†=z) :
    letI := Cplx.field real
    ComplexOverFixed (Cplx F) := by
  letI := Cplx.field real
  exact ⟨F,inferInstance,real,id,fun _ _ h => h,fun x => ⟨x,rfl⟩,rfl,rfl,
    fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem fixed_line (real : ∀ z : F, z†=z) :
    StableReturn (compactPoint (F:=F)) negPoint ∧ ¬ Reproducing F := by
  refine ⟨(stable_iff _).mpr ?_,(no_real_products real).2.1⟩
  exact fun x => ⟨x,real x,by rw [real]⟩

#print axioms Reproducing
#print axioms four_of_return
#print axioms from_coordinates
#print axioms from_four
#print axioms complex_iff
#print axioms asymmetric_iff
#print axioms complexification
#print axioms fixed_line
end Concise.FieldModel.PhaseGrowth

import BalanceAttain
import BalanceDesign
import BalanceEuclid
import BalanceGround

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionBalance
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {p q u v l m t w k : F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

open Probes (Entries)

open PhaseGrowth

/-- The countable ordered model realizes the whole nested family,
    with one point for all stages at each section. -/
theorem all_columns :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    Range.Unique K ∧ Reproducing Euclid.Complex ∧ Replies (𝟙 : Euclid.Complex) ∧
      ∀ v : Pt Euclid.Complex, ∃ p, Between (invDiag v) p ∧
        ∀ b, Between (invDiag v) b → p=b := by
  have uniq := Euclid.radial_unique.2.1
  have rep := ((complex_iff _).mp (complexification Euclid.Line Euclid.stable)).2
  refine ⟨uniq,rep,(unit_reply _).mpr ((RankTest.model_centre _).mpr ?_),?_⟩
  · obtain ⟨i,sq,sk,_⟩ := Euclid.phase
    exact ⟨i,sq,sk⟩
  intro v
  obtain ⟨p,y,hy,id⟩ := SectionPower.euclid_normal v
  have hit := (chart_meet uniq v p).mpr ⟨⟨y,hy⟩,id⟩
  exact ⟨p,hit,fun _ => unique_normalizer uniq v hit⟩

/-- Even the exact central phase and positive reproduction together
    need not fill the nested family at the unit. -/
theorem phase_without_meeting :
    ∃ (D : Type) (_ : Fld D),
      Range.Unique (Entries (compactPoint (F:=D))) ∧ ComplexOverFixed D ∧ Reproducing D ∧
      Replies (𝟙 : D) ∧ ¬ ∃ p, Between (invDiag (pe : Pt D)) p := by
  letI := Cplx.field fixed
  obtain ⟨uniq,cx,bad⟩ := SectionArch.ground_obstruction
  obtain ⟨st,rep⟩ := (complex_iff _).mp cx
  obtain ⟨i,sq⟩ := (four_phase _).mp (four_of_return st rep)
  refine ⟨Cplx Ground,inferInstance,uniq,cx,rep,(unit_reply _).mpr
    ((RankTest.model_centre _).mpr ⟨i,sq,CycleForms.forced_skew sq⟩),?_⟩
  rintro ⟨p,hit⟩
  obtain ⟨⟨y,hy⟩,id⟩ := (chart_meet uniq pe p).mp hit
  exact bad ⟨p,y,hy,id⟩

/-- In the twisted model the middle label comes arbitrarily close on
    the marked slice. There is no exact hit, or even a minimal excess.
    The same table enjoys growth, history preservation and full coverage
    after radial closure. -/
theorem approximation_without_phase :
    ∃ (D : Type) (_ : Fld D),
      let K := Entries (compactPoint (F:=D))
      Separation D ∧ Range.Unique K ∧ (∀ x, Range.Generated K x) ∧
      Release.Expands K K ∧ History.Continues K pe pf po ∧
      (∀ t : D, Cone t → t≠𝟘 → ∃ b, Replies b ∧ Cone (t + -(b + -𝟙))) ∧
      (∀ b : D, Replies b → ∃ a, Replies a ∧ Cone (b + -a) ∧ b≠a) ∧
      ¬ Replies (𝟙 : D) := by
  obtain ⟨D,inst,_,_,_,sep,_,_,_,uniq,all,_⟩ := bounded_six
  obtain ⟨A,pos,avg,_⟩ := sep.2.2.2.2.1
  have rep : Reproducing D := ⟨A,pos,avg⟩
  have no : ¬ Replies (𝟙 : D) := by
    intro h
    obtain ⟨i,sq,_⟩ := (RankTest.model_centre D).mp ((unit_reply D).mp h)
    exact sep.2.2.2.1 i sq
  exact ⟨D,inst,sep,uniq,all,Release.expands sep.1 (fun _ _ _ => Iff.rfl),
    History.persistence sep.2.1,fun _ => near_reply uniq rep,
    fun _ h => strict_improvement uniq rep h (fun eq => no (eq ▸ h)),no⟩

#print axioms all_columns
#print axioms phase_without_meeting
#print axioms approximation_without_phase
end Concise.FieldModel.SectionBalance

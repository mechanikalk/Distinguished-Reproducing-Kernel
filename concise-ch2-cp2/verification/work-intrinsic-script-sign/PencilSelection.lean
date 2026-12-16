import PencilRule
import SliceFour

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {A : (Pt F → F) → F} {B : (P3 F → F) → F}

open Probes (Entries)
open CycleForms (act boost compact hhMinus)

theorem pencil_selection (F : Type) [Fld F] :
    (∃ A : (Pt F → F) → F, Design.Positive A ∧ Design.AverageLaw compactPoint A ∧
      slice A (fun z => across z*(across z)†) = 𝟘) ↔
    ∃ d : Pt F → Pt F, CycleForms.Compatible d := by
  constructor
  · rintro ⟨A,pos,law,ret⟩
    obtain ⟨i,_,_,good,_⟩ := (pencil_rule pos law).mp ret
    exact ⟨_,good⟩
  rintro ⟨d,good⟩
  obtain ⟨i,sq,sk,_⟩ := (CycleForms.exact_iff d).mp good
  obtain ⟨pos,law⟩ := Design.positive_table sq sk
  exact ⟨_,pos,law,(pencil_rule pos law).mpr
    ⟨i,sq,sk,(CycleForms.exact_iff _).mpr ⟨_,sq,sk,fun _ => rfl⟩,slice_four sq sk⟩⟩

theorem pencil_orthogonal (F : Type) [Fld F] :
    (∃ A : (Pt F → F) → F, Design.Positive A ∧ Design.AverageLaw compactPoint A ∧
      slice A (fun z => across z*(across z)†) = 𝟘) ↔
    ∃ u v, Cycle.OrthogonalOutputs (Entries (compactPoint (F:=F))) u v :=
  (pencil_selection F).trans (product_test F)

/-- Simultaneous return is equivalent to a common operator across
    the two families, with no linearity hypothesis on J. -/
theorem pencil_dual (F : Type) [Fld F] :
    (∃ A : (Pt F → F) → F, Design.Positive A ∧ Design.AverageLaw compactPoint A ∧
      slice A (fun z => across z*(across z)†) = 𝟘) ↔
    ∃ (J : P3 F → P3 F) (d : Pt F → Pt F),
      (∀ x, J (J x) = act (-𝟙) x) ∧
      (∀ x y, hh (J x) y = -(hh x (J y))) ∧
      (∀ v x, J (boost v x) = boost v (J x)) ∧
      (∀ v x, compact (d v) x = J (boost v x)) ∧
      (∀ (v : Pt F) x y, hh (boost v x) y = hh x (boost v y)) ∧
      (∀ (v : Pt F) x y, hh (compact v x) y = -(hh x (compact v y))) ∧
      (∀ (v : Pt F) x y, hhMinus (boost v x) y = -(hhMinus x (boost v y))) ∧
      (∀ (v : Pt F) x y, hhMinus (compact v x) y = hhMinus x (compact v y)) ∧
      CycleForms.Compatible d := by
  refine (pencil_selection F).trans ?_
  constructor
  · rintro ⟨d,good⟩
    obtain ⟨J,sq,comm,mix,sk⟩ := CycleForms.central_operator d good
    exact ⟨J,d,sq,sk,comm,mix,CycleForms.boost_self,CycleForms.compact_skew,
      CycleForms.boost_skew_minus,CycleForms.compact_self_minus,good⟩
  rintro ⟨J,d,sq,sk,comm,_⟩
  obtain ⟨g,m,_⟩ := CycleForms.central_converse J sq comm sk
  exact ⟨g,m⟩

theorem pencil_model :
    ∃ A : (Pt Euclid.Complex → Euclid.Complex) → Euclid.Complex,
      Design.Positive A ∧ Design.AverageLaw compactPoint A ∧
      slice A (fun z => across z*(across z)†) = 𝟘 :=
  (pencil_selection _).mpr ⟨_,Euclid.complex_map⟩

#print axioms pencil_selection
#print axioms pencil_orthogonal
#print axioms pencil_dual
#print axioms pencil_model
end Concise.FieldModel.AngularRead

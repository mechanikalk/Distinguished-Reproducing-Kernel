import SignedFieldObstruction
import GapTower

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

open Concise.ClaudeModel Concise.ClaudeModel.Fld
variable {F : Type} [Fld F]
variable {x y k : Pt F} {H G : Pt F → Pt F → Prop}

open Concise.ContactInput (edgeReturn)

/-- Changing all marks cannot hide a missing scalar square root.
    In the other direction the standard mark suffices. -/
theorem hs_model_return_iff (F : Type) [Fld F] :
    edgeReturn (ClaudeModel.Q : Pt F → Pt F → Prop) ↔ ∀ a : F, ∃ b : F, b*b = a := by
  constructor
  · intro h
    obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp (ce_rows.mp h)
    have ne := pmx_live w.1 (ra_step w)
    apply hs_model_squares_at ne
    intro x ex
    rcases w.2.2.2.2.2.2.2.2 x ex with xo|⟨H,J,i,_,_,pair,ei,ix,_⟩
    · exact .inl (fun t q => ra_origin w t ((xo t).mp q))
    exact .inr ⟨H,J,i,am_exact w pair,ei,ix⟩
  intro squares
  obtain ⟨R,N,base⟩ := hs_model_base F
  exact hs_frame_iff.mpr ⟨pe,po,pf,R,N,base,(hs_model_closure F).mpr squares⟩

/-- A complex square with coordinates (1,1) would have norm 2.
    Its root's norm is already a square in the ground field. -/
theorem hs_model_fourth (fixed : ∀ a : F, a† = a)
    (b : Cplx F) (sq : Cplx.times b b = ⟨𝟙,𝟙⟩) :
    ∃ t : F, (t*t)*(t*t) = 𝟙+𝟙 := by
  obtain ⟨t,tt⟩ := Cplx.norm_as_square fixed b
  have product : Cplx.norm b * Cplx.norm b = Cplx.norm (Cplx.times b b) := by
    change (b.re*b.re + b.im*b.im)*(b.re*b.re + b.im*b.im) =
      (b.re*b.re + -(b.im*b.im))*(b.re*b.re + -(b.im*b.im)) +
      (b.re*b.im + b.im*b.re)*(b.re*b.im + b.im*b.re)
    fring
  have two : Cplx.norm (⟨𝟙,𝟙⟩ : Cplx F) = 𝟙+𝟙 := by
    change (𝟙 : F)*𝟙 + 𝟙*𝟙 = 𝟙+𝟙
    fring
  exact ⟨t,(congrArg (fun x => x*x) tt).trans
    (product.trans ((congrArg Cplx.norm sq).trans two))⟩

theorem hs_one_plus_i_missing (b : FieldModel.Extension) :
    b*b ≠ (⟨𝟙,𝟙⟩ : FieldModel.Extension) := by
  intro sq
  obtain ⟨t,tt⟩ := hs_model_fourth FieldModel.fixed b sq
  exact FieldModel.no_fourth t tt

/-- A nontrivial involution and a skew square root of minus one
    coexist with failure of the full return. The same frame still
    has a perpendicular motion, the slide, and local turns. -/
theorem hs_complex_frame_gap :
    let X := Pt FieldModel.Extension
    let Q := (ClaudeModel.Q : X → X → Prop)
    (∃ i : FieldModel.Extension, i*i = -𝟙 ∧ i† = -i ∧ i† ≠ i) ∧
    (∃ R N, hs_frame_base Q pe po pf R N) ∧ ¬ hs_axis_closure Q pe ∧
    ¬ edgeReturn Q ∧ ¬ ∃ e K L, rax_solution Q e K L := by
  intro X Q
  have gap : ¬ ∀ a : FieldModel.Extension, ∃ b : FieldModel.Extension, b*b = a := by
    intro roots
    obtain ⟨b,sq⟩ := roots ⟨𝟙,𝟙⟩
    exact hs_one_plus_i_missing b sq
  have no : ¬ edgeReturn Q := fun h => gap ((hs_model_return_iff FieldModel.Extension).mp h)
  exact ⟨⟨Cplx.i FieldModel.Ground,Cplx.i_sq FieldModel.fixed,Cplx.i_conj FieldModel.fixed,
      Cplx.i_conj_ne FieldModel.fixed⟩,hs_model_base FieldModel.Extension,
    fun closed => gap ((hs_model_closure FieldModel.Extension).mp closed),no,
    fun sol => no (ce_rows.mpr (rax_input.mpr sol))⟩

#print axioms hs_model_return_iff
#print axioms hs_model_fourth
#print axioms hs_one_plus_i_missing
#print axioms hs_complex_frame_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

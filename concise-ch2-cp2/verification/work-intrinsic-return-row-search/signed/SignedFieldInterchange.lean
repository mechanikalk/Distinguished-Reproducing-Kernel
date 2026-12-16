import SignedOrbitFrame
import SignedFieldGap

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

/-- Every live axis point is accessible by an ordinary pair in
    every comparison field. No square condition is needed here. -/
theorem hs_field_access {a : Pt F} (al : Aligned ClaudeModel.Q pe a) :
    SameRow ClaudeModel.Q po a ∨
      ∃ H G, pmv_pair ClaudeModel.Q H G ∧ H pe a := by
  obtain ⟨c,eq⟩ := (FieldModel.model_axis_iff a).mp (hs_model_radial al)
  cases eq
  rcases Fld.dec c 𝟘 with blank|live
  · cases blank
    exact .inl (fun _ => Iff.rfl)
  exact .inr ⟨_,_,pmv_of (hs_model_scale_pair live),
    pair_eq (by fring [sm,pe]) (by fring [sm,pe])⟩

/-- Test only one target. The two pairs are quantified independently.
    The common column alone forces their first actions to agree. -/
theorem hs_field_shared {a : F} (na : a ≠ 𝟘) :
    (∃ u v : Pt F,
      (∃ H G, pmv_pair ClaudeModel.Q H G ∧ H pe u ∧ G v pe) ∧
      (∃ A B, pmv_pair ClaudeModel.Q A B ∧ A u (sm a pe) ∧ B v pe)) ↔
    ∃ b : F, b*b = a := by
  obtain ⟨R,N,base⟩ := hs_model_base F
  have off := (hs_orbit_outside base).2
  constructor
  · rintro ⟨u,v,⟨H,G,p,eu,ve⟩,A,B,q,ua,ve'⟩
    obtain ⟨z,uz⟩ := p.1.1 u
    have za := hs_orbit_agree base.1 hs_field_access off p q ve ve' uz ua
    obtain ⟨c,m⟩ := hs_model_scalar (rw_motion_reflect base.1 hs_field_access off p)
    have eq : sm (c*c) pe = sm c (sm c pe) := pair_eq (mulA _ _ _) (mulA _ _ _)
    exact ⟨c,hs_model_injective pe_ne (eq.trans ((congrArg (sm c) (m _ _ eu)).symm.trans
      ((m _ _ uz).symm.trans (row_inj za))))⟩
  rintro ⟨b,sq⟩
  have nb : b ≠ 𝟘 := by
    intro z
    exact na (sq.symm.trans ((congrArg (fun t => b*t) z).trans (Fld.mul_zero b)))
  have p := pmv_of (hs_model_scale_pair nb)
  obtain ⟨v,ve⟩ := p.2.1.2.1 pe
  have eq : sm a pe = sm b (sm b pe) :=
    (congrArg (fun t => sm t pe) sq).symm.trans (pair_eq (mulA _ _ _) (mulA _ _ _))
  exact ⟨sm b pe,v,⟨_,_,p,rfl,ve⟩,_,_,p,eq,ve⟩

/-- In the existing extension with a skew square root of minus one,
    a single motion reaches the row for one plus i. Two placements
    with the same second input cannot reach this particular row. -/
theorem hs_field_missed :
    let a := (⟨𝟙,𝟙⟩ : FieldModel.Extension)
    let Q := (ClaudeModel.Q : Pt FieldModel.Extension → Pt FieldModel.Extension → Prop)
    (∃ H G, sc_pair Q H G ∧ H pe (sm a pe)) ∧
    ¬ (∃ u v, (∃ H G, pmv_pair Q H G ∧ H pe u ∧ G v pe) ∧
        (∃ A B, pmv_pair Q A B ∧ A u (sm a pe) ∧ B v pe)) := by
  intro a Q
  have na : a ≠ 𝟘 := fun z => hs_one_plus_i_missing 𝟘 ((Fld.mul_zero _).trans z.symm)
  refine ⟨⟨_,_,hs_model_scale_pair na,rfl⟩,?_⟩
  intro moves
  obtain ⟨b,sq⟩ := (hs_field_shared na).mp moves
  exact hs_one_plus_i_missing b sq

theorem hs_field_test (F : Type) [Fld F] :
    hs_interchange (ClaudeModel.Q : Pt F → Pt F → Prop) pe ↔
      ∀ a : F, ∃ b : F, b*b = a := by
  obtain ⟨R,N,base⟩ := hs_model_base F
  exact (hs_orbit_frame base).trans (hs_model_closure F)

#print axioms hs_field_access
#print axioms hs_field_shared
#print axioms hs_field_missed
#print axioms hs_field_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

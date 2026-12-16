import ReadingSymmetry

/- Both readings are fixed. The first squares to the sum of two units.
   A norm comparison with zero would produce a fourth root of two
   in the ground field. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Plus Times)
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Probes (Entries)
open Readings (Reading reading_self_iff)

theorem row_unordered {P : Pt Extension → Pt Extension → Prop} (eq : Equivalent Q P)
    {A : Pt Extension → Pt Extension → Pt Extension → Prop} (rows : RowGraph P pe pf po A) :
    ∃ x, Reading A x x ∧ Reading A po po ∧
      (∃ t, Plus P pe pf pe pe t ∧ Times P pe pf x x t) ∧ ¬ Compares P pe po x := by
  have d := model_tests Extension
  have dp := move_tests d eq
  have h := dp.1.geometry
  have m := twin_mobile dp (gap_twin d eq (model_twin Extension))
  obtain ⟨b,sq⟩ := field_root_two fixed
  let a : Extension := Cplx.ofReal b
  have star : a†=a := Cplx.ext rfl neg_zero
  have double : a*a = 𝟙+𝟙 := by
    change Cplx.times (Cplx.ofReal b) (Cplx.ofReal b) =
      Cplx.plus (Cplx.ofReal 𝟙) (Cplx.ofReal 𝟙)
    apply Cplx.ext
    · change b*b + -((𝟘:Ground)*𝟘) = 𝟙+𝟙
      rw [mul_zero,neg_zero,add0,sq]
    change b*𝟘+𝟘*b=(𝟘:Ground)+𝟘
    rw [mul_zero,zero_mul]
  have ax := (gap_adjoint d eq _ _).mp
    ((model_adjoint_iff a (a,𝟘)).mpr (pair_eq star.symm rfl))
  have add : Plus P pe pf pe pe (a*a,𝟘) :=
    (gap_plus d eq _ _ _).mp ((model_plus_iff 𝟙 𝟙 _).mpr (pair_eq double rfl))
  have xx := (gap_times d eq _ _ _).mp (model_times a a)
  refine ⟨(a,𝟘),(reading_self_iff h rows).mpr ax,
    (reading_self_iff h rows).mpr (adjoint_zero h.spine),⟨_,add,xx⟩,?_⟩
  intro cmp
  have gap := m.panel.moves.commute h.spine.origin
    (m.panel.moves.plus_zero ax.1 h.spine.origin)
  have sign := (norm_compare_gap h.spine h.anchor m gap).mp cmp
  obtain ⟨y,root⟩ := sign_fourth fixed sq ((gap_sign d eq _).mpr sign)
  exact no_fourth y root

theorem function_unordered :
    let K := Entries (compactPoint (F:=Extension))
    let P := Links K
    let A := RowQuadrance P pe pf po
    ∃ x, Reading A x x ∧ Reading A po po ∧
      (∃ t, Plus P pe pf pe pe t ∧ Times P pe pf x x t) ∧ ¬ Compares P pe po x := by
  intro K P A
  have g : Agree constructedTable K := function_gap.1
  have eq : Equivalent Q P := fun x y => ((model_return Extension).2 x y).trans
    (or_congr (g.edges x y) (g.edges y x))
  exact row_unordered eq (A:=A) (.inl fun _ _ _ => Iff.rfl)

#print axioms row_unordered
#print axioms function_unordered
end Concise.FieldModel

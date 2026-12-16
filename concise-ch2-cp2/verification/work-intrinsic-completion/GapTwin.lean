import CentreEntry

/- Coordinate conjugation realizes the twin relation on each field plane.
   A neighbour of a nonzero axial point supplies the required dilation. -/
set_option autoImplicit false
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

theorem model_twin (F : Type) [Fld F] :
    TwinRepresentative (Q : Pt F → Pt F → Prop) pe pf := by
  have geom := (model_tests F).1.geometry
  apply contact_to_twin geom.spine geom.anchor
  let g : Pt F → Pt F := fun x => (x.1†, x.2†)
  have gg (x : Pt F) : g (g x) = x := pair_eq (cjJ x.1) (cjJ x.2)
  have edge (x y : Pt F) : Q x y ↔ Q (g x) (g y) := by
    have eq : h (g x) (g y) = h y x := by
      change x.1† * y.1†† + x.2† * y.2†† = y.1 * x.1† + y.2 * x.2†
      rw [cjJ, cjJ, mulC _ y.1, mulC _ y.2]
    show Q x y ↔ h (g x) (g y) = -𝟙
    rw [eq]
    exact ⟨Q_symm, Q_symm⟩
  refine ⟨⟨g, fun {x y} eq => (gg x).symm.trans ((congrArg g eq).trans (gg y)),
    fun y => ⟨g y, gg y⟩, edge⟩, pair_eq cj1 cj0, pair_eq cj0 cj1, ?_⟩
  intro x rx nx
  have low : x.2 = 𝟘 := by
    have d : 𝟙 * x.2 + -(𝟘 * x.1) = 𝟘 := radial_det rx
    rw [one_mul, zero_mul, neg_zero, add0] at d
    exact d
  obtain ⟨y, hit⟩ := nbr (not_origin.mp nx)
  have product : y.1 * x.1† = -𝟙 := by
    have eq : y.1 * x.1† + y.2 * x.2† = -𝟙 := Q_symm hit
    rw [low, cj0, mul_zero, add0] at eq
    exact eq
  have live : y.1 ≠ 𝟘 := by
    intro z
    rw [z, zero_mul] at product
    exact neg_one_ne_zero product.symm
  refine ⟨_, sm y.1 pe, sm y.1 (g x), scale_parallel live,
    ⟨po, origin_iff'.mpr rfl, pair_eq (mul_zero _).symm (mul_zero _).symm⟩,
    rfl, rfl, ?_, Q_symm ?_⟩
  · show h (sm y.1 pe) x = -𝟙
    have axis : h pe x = x.1† := by fring [h, pe]
    rw [h_sm_left, axis, product]
  · exact (h_pe (sm y.1 (g x))).trans product

#print axioms model_twin
end Concise.FieldModel

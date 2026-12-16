import FieldWitness

/- The incidence relation distinguishes the two planes without any chosen marks.
   A bridge would carry the quarter turn to a radial symmetry of the ground plane.
   Every such symmetry there squares to the identity. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open Concise.NativeIncidencePlane (Radial)
open Concise.NativeIncidenceDiagram.LocalBook.Profile (Bridge)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

theorem no_incidence_bridge (G : Pt Extension → Pt Ground → Prop) : ¬ Bridge Q Q G := by
  intro d
  obtain ⟨i,ii,ci,_⟩ := imaginary
  have norm : i * i† = 𝟙 := by rw [ci, mul_neg, ii, neg_neg]
  have nz : i ≠ 𝟘 := fun e => Fld.one_ne_zero (norm.symm.trans (by rw [e, zero_mul]))
  have turn (x y : Pt Extension) : Q x y ↔ Q (sm i x) (sm i y) := by
    unfold Q
    rw [h_sm_left, h_sm_right, ← mulA, norm, one_mul]
  let D := fun a b : Pt Ground => ∃ x, G x a ∧ G (sm i x) b
  have b : Bridge Q Q D := by
    constructor
    · intro a
      obtain ⟨x,hx⟩ := d.right a
      obtain ⟨u,hu⟩ := d.left (sm i x)
      exact ⟨u,x,hx,hu⟩
    · intro u
      obtain ⟨z,hz⟩ := d.right u
      obtain ⟨x,rfl⟩ := (scale_parallel nz).onto z
      obtain ⟨a,ha⟩ := d.left x
      exact ⟨a,x,ha,hz⟩
    · rintro _ _ _ _ ⟨x,hx,hu⟩ ⟨y,hy,hv⟩
      exact (d.edge hx hy).symm.trans ((turn x y).trans (d.edge hu hv))
  have ray : ∀ {a u}, D a u → Radial Q a u := by
    rintro a u ⟨x,hx,hu⟩
    obtain ⟨v,hv⟩ := d.ray hx (radial_sm i x)
    exact row_inj (d.same_row hv.1 hu) ▸ hv.2.2
  have p := (model_tests Ground).1.geometry.spine
  obtain ⟨c,scale⟩ := par_scal (phase_parallel p b ray) (p.bridge_pin b)
  -- Apply incidence preservation to the two opposite unit vectors.
  have cc : c * c = 𝟙 := by
    obtain ⟨u,hu⟩ := b.left (sm (-𝟙) pe)
    obtain ⟨v,hv⟩ := b.left pe
    have edge : h (sm (-𝟙) pe) (pe : Pt Ground) = -𝟙 :=
      (h_pe _).trans (mul1 _)
    have image : h u v = -𝟙 := (b.edge hu hv).mp edge
    rw [scale _ _ hu, scale _ _ hv, h_sm_left, h_sm_right, fixed, edge,
      ← mulA, mul_neg, mul1] at image
    exact neg_inj image
  obtain ⟨a,ha⟩ := d.left pe
  obtain ⟨u,hu⟩ := d.left (sm i pe)
  obtain ⟨v,hv⟩ := d.left (sm i (sm i pe))
  have back : v = a := by
    rw [scale u v ⟨_,hu,hv⟩, scale a u ⟨_,ha,hu⟩]
    exact pair_eq (by show c * (c * a.1) = a.1; rw [← mulA, cc, one_mul])
      (by show c * (c * a.2) = a.2; rw [← mulA, cc, one_mul])
  rw [back] at hv
  have eq : (pe : Pt Extension) = sm i (sm i pe) := row_inj (d.flip.same_row ha hv)
  have first : (𝟙 : Extension) = i * (i * 𝟙) := congrArg Prod.fst eq
  rw [mul1, ii] at first
  exact one_ne_neg_one first

theorem no_links_bridge (G : Pt Extension → Pt Ground → Prop) :
    ¬ Bridge (Links (Dual Q pe true)) (Links (Dual Q pe true)) G := by
  intro d
  refine no_incidence_bridge G ⟨d.left,d.right,?_⟩
  intro x y a b hx hy
  exact ((model_return Extension).2 x y).trans
    ((d.edge hx hy).trans ((model_return Ground).2 a b).symm)

#print axioms no_incidence_bridge
#print axioms no_links_bridge
end Concise.FieldModel
